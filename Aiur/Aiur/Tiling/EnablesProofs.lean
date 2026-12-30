import Aiur.Tiling.Enables
import Aiur.Tiling.Refinement
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas
import Batteries.Tactic.OpenPrivate

/-!
# Boolean enables, soundness proofs

Soundness theorems for the boolean-enable checkers defined in
`Aiur.Tiling.Enables` (`boolean_of_checkEnables`, `boolean_of_checkChipEnables`,
and supporting lemmas).
-/

namespace Aiur.Tiling.Bridge

open Aiur.Circuit
open Aiur.Optimized

open private SingleVarState SingleVarState.zero SingleVarState.one SingleVarState.many singleVarAux singleVar? splitTerms splitTerms_lengths from Aiur.Tiling.Enables
open private mergeTerms mergeSortTerms coalesceTerms isStrictAscTerms constVal? insertImplSet insertParents insertCliqueVars from Aiur.Tiling.Enables
open private insertMultiImpl affineHash monicAffine insertDirectBoolMap insertDirectBoolPair checkDirectBoolMap recordDirectBoolOpt recordDirectBoolMap from Aiur.Tiling.Enables
open private addAff negAff canonAff extractVarRoot splitVarCoeff extractCascadeAff affSubVar affVarSub from Aiur.Tiling.Enables
open private isKnownBoolAff varsListHash PreState PreState.mk PreState.boolSet PreState.directBool PreState.directList PreState.zeroGuards from Aiur.Tiling.Enables
open private PreState.oneGuards PreState.cascades PreState.linAffs PreState.mulAffs recordHalfGuard recordPreNonMul recordPreDirect recordPreConstraint from Aiur.Tiling.Enables
open private cascadePass runCascades PreResult PreResult.mk PreResult.boolSet PreResult.directBool PreResult.directList PreResult.cascades from Aiur.Tiling.Enables
open private PreResult.linAffs PreResult.mulAffs collectBoolAndPre PairwiseOrtho EdgeMapSound orientedEdgesOf allOrientedEdges insertPrefixEdge from Aiur.Tiling.Enables
open private buildPrefixEdgeMap hasOutEdge chooseBestAux chooseBestFrom chooseNextStep walkChain collectChainStarts collectPrefixChains from Aiur.Tiling.Enables
open private insertBoolFromAff applyBoolAffList applyPrefixBoolChains refineBoolWithPrefixChains recordDirectBool recordLinearFacts recordUniformProdFacts recordSemiUniPair from Aiur.Tiling.Enables
open private recordSemiUniformProdFacts recordNonMul collectFactsFromPre checkMultiImplChainList checkMultiImplCollapse applyMultiImplCollapses parentsAncMap proposeMultiImplCollapses from Aiur.Tiling.Enables
open private guardValid checkExclLift applyExclLifts collectAncestorVars proposeExclLifts checkForcedZero applyForcedZeros proposeForcedZeros from Aiur.Tiling.Enables
open private findPathBfs findRootProof rootProofTargets rootProofListTargets hasStrictAncestorIn liftVarToClique rootChain buildSignedCertRec from Aiur.Tiling.Enables
open private buildSignedCert pmAffineOf isKnownBoolSum addParentImpls recordMixedFormA recordMixedFormB recordMixedPair collectMixedFacts from Aiur.Tiling.Enables
open private isKnownBoolAffWithFacts parentSumOf addDirectBoolList hasCommonClique extractChainCliqueVars extractChainUniformVars applyOneChainFacts collectPrefixChainFacts from Aiur.Tiling.Enables
open private diffBoolOf applyCliqueSubstForCid applyCliqueSubstList applyOneDirectSubst collectDirectSubstFacts checkBuiltSignedCert boolAffineCheckRaw varsOfAcc from Aiur.Tiling.Enables
open private fastVarsDedup isConstOne exprHash fastDedupExprAux fastDedupExpr findCoeff substCompositeAff affFresh from Aiur.Tiling.Enables
open private buildDirectBoolMap VirtState VirtState.mk VirtState.boolSet VirtState.dbl VirtState.linAffs VirtState.mulAffs VirtState.remItems from Aiur.Tiling.Enables
open private maxVarTerms maxVarAffList maxVarMulList maxVarRemItems maxVarVirt virtStateFresh findNonBoolPivot selectCompositeAux from Aiur.Tiling.Enables
open private selectComposite applyCompositeLift liftComposites checkVirtualComposite fmtField fmtExpr from Aiur.Tiling.Enables

variable {F : Type} [Field F] [DecidableEq F]

theorem boolDirect_sound {cs : List (ArithExpr F)} {e : ArithExpr F} {w : Var → F}
    (h : boolDirect cs e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  simp only [boolDirect, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (h | h) | ⟨c, hc, h | h⟩
  · left
    have := Poly.Identical.denote w h
    rw [Poly.denote_ofExpr] at this
    simpa [Poly.denote] using this
  · right
    have := Poly.Identical.denote w h
    rw [Poly.denote_ofExpr] at this
    simpa [Poly.denote, Poly.const, Mono.eval] using this
  · have zero := sat c hc
    have := Poly.Identical.denote w h
    rw [Poly.denote_ofExpr, Poly.denote_ofExpr, zero] at this
    simp only [boolExpr, Scalar.Circuit.ArithExpr.denote] at this
    rcases mul_eq_zero.mp this.symm with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · have zero := sat c hc
    have := Poly.Identical.denote w h
    rw [Poly.denote_ofExpr, Poly.denote_ofExpr, zero] at this
    simp only [Scalar.Circuit.ArithExpr.denote] at this
    have : e.denote w * (1 - e.denote w) = 0 := by rw [mul_sub, mul_one]; exact this.symm
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm

theorem boolCert_sound {cs : List (ArithExpr F)} {w : Var → F}
    (sat : Scalar.Circuit.Satisfies cs w) :
    ∀ {e : ArithExpr F}, boolCert cs e = true → e.denote w = 0 ∨ e.denote w = 1
  | .const _, h => boolDirect_sound h sat
  | .var _, h => boolDirect_sound h sat
  | .add _ _, h => boolDirect_sound h sat
  | .mul x y, h => by
      simp only [boolCert, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨hx, hy⟩
      · exact boolDirect_sound h sat
      · have bx := boolCert_sound sat hx
        have byy := boolCert_sound sat hy
        simp only [Scalar.Circuit.ArithExpr.denote]
        rcases bx with bx | bx <;> rcases byy with byy | byy <;> simp [bx, byy]
  | .sub x y, h => by
      simp only [boolCert, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨hx, hy⟩
      · exact boolDirect_sound h sat
      · have one := Poly.Identical.denote w hx
        rw [Poly.denote_ofExpr] at one
        simp only [Poly.denote, Poly.const, Mono.eval] at one
        simp only [List.map_cons, List.map_nil, List.prod_nil, mul_one, List.sum_cons,
          List.sum_nil, add_zero] at one
        have byy := boolCert_sound sat hy
        simp only [Scalar.Circuit.ArithExpr.denote, one]
        rcases byy with byy | byy <;> simp [byy]

theorem substVar_denote (v : Var) (k : F) (w : Var → F) (at_ : w v = k) :
    ∀ e : ArithExpr F, (substVar v k e).denote w = e.denote w
  | .const _ => rfl
  | .var u => by
      by_cases h : u = v
      · subst h; simp [substVar, Scalar.Circuit.ArithExpr.denote, at_]
      · simp [substVar, h, Scalar.Circuit.ArithExpr.denote]
  | .add x y => by simp [substVar, Scalar.Circuit.ArithExpr.denote, substVar_denote v k w at_ x,
      substVar_denote v k w at_ y]
  | .sub x y => by simp [substVar, Scalar.Circuit.ArithExpr.denote, substVar_denote v k w at_ x,
      substVar_denote v k w at_ y]
  | .mul x y => by simp [substVar, Scalar.Circuit.ArithExpr.denote, substVar_denote v k w at_ x,
      substVar_denote v k w at_ y]

theorem addVars_denote {w : Var → F} :
    ∀ {e : ArithExpr F} {I : List Var}, addVars e = some I → e.denote w = (I.map w).sum
  | .var v, I, h => by
      simp only [addVars, Option.some.injEq] at h
      subst h; simp [Scalar.Circuit.ArithExpr.denote]
  | .add x y, I, h => by
      simp only [addVars, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [Scalar.Circuit.ArithExpr.denote, addVars_denote ha, addVars_denote hb]
  | .const _, _, h => by simp [addVars] at h
  | .sub _ _, _, h => by simp [addVars] at h
  | .mul _ _, _, h => by simp [addVars] at h

theorem sumExpr_denote (w : Var → F) (vs : List Var) : (sumExpr vs).denote w = (vs.map w).sum := by
  induction vs with
  | nil => simp [sumExpr, Scalar.Circuit.ArithExpr.denote]
  | cons v vs ih =>
      simp only [sumExpr, List.foldr_cons] at ih ⊢
      simp [Scalar.Circuit.ArithExpr.denote, ih]

/-- A sum of `0`/`1` values over a finset is the number of ones. -/
theorem finset_sum_bits {S : Finset Var} {w : Var → F} (bits : ∀ j ∈ S, w j = 0 ∨ w j = 1) :
    ∑ j ∈ S, w j = ((S.filter fun j => w j = 1).card : F) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rcases bits j hj with h | h <;> simp [h]

theorem boolSum_sound {cs : List (ArithExpr F)} {bound : Nat} {e : ArithExpr F} {w : Var → F}
    (small : SmallCast F bound) (h : boolSum cs bound e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  unfold boolSum at h
  cases hI : addVars e with
  | none => simp [hI] at h
  | some I =>
    simp only [hI, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at h
    obtain ⟨nodupI, c, _, ⟨⟨sub, bitsJ⟩, sumJ⟩, short⟩ := h
    set J := (varsOf c).dedup
    have nodupJ : J.Nodup := List.nodup_dedup _
    have bits : ∀ j ∈ J.toFinset, w j = 0 ∨ w j = 1 := fun j hj => by
      have := boolDirect_sound (bitsJ j (List.mem_toFinset.mp hj)) sat
      simpa [Scalar.Circuit.ArithExpr.denote] using this
    have total := boolDirect_sound sumJ sat
    rw [sumExpr_denote, ← List.sum_toFinset _ nodupJ, finset_sum_bits bits] at total
    set k := (J.toFinset.filter fun j => w j = 1).card
    have kle : k ≤ J.length :=
      (Finset.card_filter_le _ _).trans (List.toFinset_card_le J)
    have kOne : k ≤ 1 := by
      rcases total with t | t
      · have := small k (by omega) t; omega
      · by_contra big
        have : ((k - 1 : Nat) : F) = 0 := by
          rw [Nat.cast_sub (by omega), t]; simp
        have := small (k - 1) (by omega) this
        omega
    have subset : I.toFinset ⊆ J.toFinset := fun i hi =>
      List.mem_toFinset.mpr (sub i (List.mem_toFinset.mp hi))
    have bitsI : ∀ i ∈ I.toFinset, w i = 0 ∨ w i = 1 := fun i hi => bits i (subset hi)
    rw [addVars_denote hI, ← List.sum_toFinset _ nodupI, finset_sum_bits bitsI]
    have le : (I.toFinset.filter fun j => w j = 1).card ≤ k :=
      Finset.card_le_card (Finset.filter_subset_filter _ subset)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le.trans kOne) with h0 | h1
    · left; rw [h0]; simp
    · right; rw [h1]; simp

theorem boolLinear_sound {cs : List (ArithExpr F)} {bound : Nat} {e : ArithExpr F} {w : Var → F}
    (small : SmallCast F bound) (h : boolLinear cs bound e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  change Scalar.Circuit.ArithExpr.denote w e = 0 ∨ Scalar.Circuit.ArithExpr.denote w e = 1
  simp only [boolLinear, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨_, sum⟩, same | compl⟩ := h
  · have := Poly.Identical.denote w same
    rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at this
    rw [this]
    exact boolSum_sound small sum sat
  · have := Poly.Identical.denote w compl
    rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at this
    rw [this]
    simp only [Scalar.Circuit.ArithExpr.denote]
    rcases boolSum_sound small sum sat with b | b <;> simp [b]

theorem denote_congr_vars {w a : Var → F} :
    ∀ (x : ArithExpr F), (∀ v ∈ varsOf x, w v = a v) →
      Scalar.Circuit.ArithExpr.denote w x = Scalar.Circuit.ArithExpr.denote a x
  | .const _, _ => rfl
  | .var v, h => by simp [Scalar.Circuit.ArithExpr.denote, h v (by simp [varsOf])]
  | .add x y, h => by
      simp only [Scalar.Circuit.ArithExpr.denote]
      rw [denote_congr_vars x fun v hv => h v (by simp [varsOf, hv]),
        denote_congr_vars y fun v hv => h v (by simp [varsOf, hv])]
  | .sub x y, h => by
      simp only [Scalar.Circuit.ArithExpr.denote]
      rw [denote_congr_vars x fun v hv => h v (by simp [varsOf, hv]),
        denote_congr_vars y fun v hv => h v (by simp [varsOf, hv])]
  | .mul x y, h => by
      simp only [Scalar.Circuit.ArithExpr.denote]
      rw [denote_congr_vars x fun v hv => h v (by simp [varsOf, hv]),
        denote_congr_vars y fun v hv => h v (by simp [varsOf, hv])]

theorem boolEnum_sound {cs : List (ArithExpr F)} {e : ArithExpr F} {w : Var → F}
    (h : boolEnum cs e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  change Scalar.Circuit.ArithExpr.denote w e = 0 ∨ Scalar.Circuit.ArithExpr.denote w e = 1
  simp only [boolEnum, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, inV⟩, cases⟩ := h
  set V := boolVars cs e
  have bits : ∀ v ∈ V, w v = 0 ∨ w v = 1 := by
    intro v hv
    have hb : boolDirect cs (.var v) = true := (List.mem_filter.mp hv).2
    simpa [Scalar.Circuit.ArithExpr.denote] using boolDirect_sound hb sat
  set S := V.filter fun v => decide (w v = 1)
  have agree : ∀ v ∈ V, w v = indicator S v := by
    intro v hv
    simp only [indicator, S, List.mem_filter, decide_eq_true_eq]
    rcases bits v hv with h0 | h1
    · have : ¬ w v = 1 := by rw [h0]; exact zero_ne_one
      simp [h0]
    · simp [hv, h1]
  have hS := cases S (List.mem_sublists.mpr (List.filter_sublist))
  have congrE := denote_congr_vars e fun v hv => agree v (inV v hv)
  rw [congrE]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hS
  rcases hS with (hC | h0) | h1
  · exfalso
    have : (cs.filter fun c => (varsOf c).all (· ∈ V)).all
        (fun c => decide (Scalar.Circuit.ArithExpr.denote (indicator S) c = 0)) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      have hc' := List.mem_filter.mp hc
      have allV : ∀ v ∈ varsOf c, v ∈ V := by
        simpa [List.all_eq_true] using hc'.2
      rw [decide_eq_true_eq, ← denote_congr_vars c fun v hv => agree v (allV v hv)]
      exact sat c hc'.1
    rw [this] at hC
    exact Bool.false_ne_true hC.symm
  · exact Or.inl h0
  · exact Or.inr h1

theorem boolAny_sound {cs : List (ArithExpr F)} {bound : Nat} {e : ArithExpr F} {w : Var → F}
    (small : SmallCast F bound) (h : boolAny cs bound e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  simp only [boolAny, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact boolCert_sound sat h
  · exact boolSum_sound small h sat
  · exact boolLinear_sound small h sat
  · exact boolEnum_sound h sat

theorem boolCertAt_sound {cs : List (ArithExpr F)} {bound : Nat} {sel : Var} {e : ArithExpr F}
    {w : Var → F} (small : SmallCast F bound) (h : boolCertAt cs bound sel e = true)
    (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  simp only [boolCertAt, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨⟨c, hc, silent⟩, h⟩
  · exact boolAny_sound small h sat
  · by_cases on : w sel = 1
    · rw [← substVar_denote sel 1 w on e]
      exact boolAny_sound small h sat
    · left
      have := Poly.Identical.denote w silent
      rw [Poly.denote_ofExpr, Poly.denote_ofExpr, sat c hc] at this
      simp only [Scalar.Circuit.ArithExpr.denote] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr (Ne.symm on))

/-- `checkEnables` discharges `Boolean` on every row satisfying the activated
chip's constraints. -/
theorem boolean_of_checkEnables {bound : Nat} (small : SmallCast F bound) {c : Chip F}
    (ok : checkEnables bound c = true) {w : Var → F}
    (sat : Scalar.Circuit.Satisfies (Activation.compile c).constraints w) : Boolean c w := by
  simp only [checkEnables, Bool.and_eq_true, List.all_eq_true] at ok
  exact ⟨fun s hs => boolCertAt_sound small (ok.1 s hs) sat,
    fun m hm => boolCertAt_sound small (ok.2 m hm) sat⟩

theorem extractQuad_denote {v : Var} :
    ∀ {p : Poly F} {c0 c1 c2 : F},
      extractQuad v p = some (c0, c1, c2) →
      ∀ w : Var → F, p.denote w = c0 + c1 * w v + c2 * (w v * w v)
  | [], c0, c1, c2, h, w => by
      simp only [extractQuad, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Poly.denote]
  | (m, k) :: rest, c0, c1, c2, h, w => by
      simp only [extractQuad, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r0, r1, r2⟩, hr, hstep⟩ := h
      have ih := extractQuad_denote hr w
      rw [Poly.denote_cons, ih]
      by_cases hm0 : m == []
      · simp only [hm0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        have hm : m = [] := beq_iff_eq.mp hm0
        subst hm
        simp only [Mono.eval_nil, mul_one]
        ring
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hm1 : m == [v]
        · simp only [hm1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl, rfl⟩ := hstep
          have hm : m = [v] := beq_iff_eq.mp hm1
          subst hm
          simp only [Mono.eval_cons, Mono.eval_nil, mul_one]
          ring
        · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hm2 : m == [v, v]
          · simp only [hm2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
            obtain ⟨rfl, rfl, rfl⟩ := hstep
            have hm : m = [v, v] := beq_iff_eq.mp hm2
            subst hm
            simp only [Mono.eval_cons, Mono.eval_nil, mul_one]
            ring
          · simp only [hm2, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hstep

theorem forcesBoolQuad_sound {c0 c1 c2 x : F}
    (hf : forcesBoolQuad c0 c1 c2 = true) (hz : c0 + c1 * x + c2 * (x * x) = 0) :
    x = 0 ∨ x = 1 := by
  unfold forcesBoolQuad at hf
  by_cases h2 : c2 = 0
  · subst h2
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hf hz
    by_cases h1 : c1 = 0
    · subst h1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
        zero_mul, add_zero] at hf hz
      exact False.elim (hf hz)
    · have h1b : (c1 != 0) = true := bne_iff_ne.mpr h1
      simp only [h1b, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with rfl | hsum
      · rw [zero_add] at hz
        exact Or.inl ((mul_eq_zero.mp hz).resolve_left h1)
      · have h0 : c0 = -c1 := eq_neg_of_add_eq_zero_right hsum
        rw [h0] at hz
        have : c1 * (x - 1) = 0 := by linear_combination hz
        exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1))
  · have h2b : (c2 != 0) = true := bne_iff_ne.mpr h2
    simp only [h2b, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨rfl, hsum⟩ := hf
    have h1 : c1 = -c2 := eq_neg_of_add_eq_zero_right hsum
    rw [h1] at hz
    have : c2 * (x * (x - 1)) = 0 := by linear_combination hz
    have hprod := (mul_eq_zero.mp this).resolve_left h2
    rcases mul_eq_zero.mp hprod with hx0 | hx1
    · exact Or.inl hx0
    · exact Or.inr (sub_eq_zero.mp hx1)

theorem univarBoolVar_sound {c : ArithExpr F} {v : Var} {w : Var → F}
    (h : univarBoolVar c = some v) (hc : c.denote w = 0) :
    w v = 0 ∨ w v = 1 := by
  unfold univarBoolVar at h
  cases hd : singleVar? c with
  | none => simp [hd] at h
  | some u =>
    simp only [hd] at h
    split at h
    · cases hq : extractQuad u (Poly.norm (Poly.ofExpr c)) with
      | none => simp [hq] at h
      | some triple =>
        rcases triple with ⟨c0, c1, c2⟩
        simp only [hq] at h
        split at h
        · rename_i hf
          simp only [Option.some.injEq] at h
          subst h
          have hden := extractQuad_denote hq w
          rw [Poly.denote_norm, Poly.denote_ofExpr] at hden
          change c.denote w = _ at hden
          rw [hc] at hden
          exact forcesBoolQuad_sound hf hden.symm
        · cases h
    · cases h

omit [DecidableEq F] in
theorem negTerms_sum (w : Var → F) : ∀ ts : List (Var × F),
    ((negTerms ts).map fun t => t.2 * w t.1).sum = -(ts.map fun t => t.2 * w t.1).sum
  | [] => by simp [negTerms]
  | (_, _) :: rest => by
      have ih := negTerms_sum w rest
      unfold negTerms at ih ⊢
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

omit [DecidableEq F] in
theorem scaleAffine_denote (w : Var → F) (s : F) (a : List (Var × F) × F) :
    affineDenote w (scaleAffine s a) = s * affineDenote w a := by
  unfold affineDenote scaleAffine
  suffices ∀ ts : List (Var × F),
      ((ts.map fun t => (t.1, s * t.2)).map fun t => t.2 * w t.1).sum =
        s * (ts.map fun t => t.2 * w t.1).sum by
    rw [this a.1]; ring
  intro ts
  induction ts with
  | nil => simp
  | cons _ rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

omit [DecidableEq F] in
private theorem splitTerms_sum (w : Var → F) : ∀ zs : List (Var × F),
    ((splitTerms zs).1.map fun t => t.2 * w t.1).sum +
      ((splitTerms zs).2.map fun t => t.2 * w t.1).sum =
    (zs.map fun t => t.2 * w t.1).sum
  | [] => by simp [splitTerms]
  | [_] => by simp [splitTerms]
  | _ :: _ :: rest => by
      have ih := splitTerms_sum w rest
      simp only [splitTerms, List.map_cons, List.sum_cons]
      linear_combination ih

omit [DecidableEq F] in
private theorem mergeTerms_sum (w : Var → F) : ∀ xs ys : List (Var × F),
    ((mergeTerms xs ys).map fun t => t.2 * w t.1).sum =
      (xs.map fun t => t.2 * w t.1).sum + (ys.map fun t => t.2 * w t.1).sum
  | [], ys => by simp [mergeTerms]
  | _ :: _, [] => by simp [mergeTerms]
  | (v1, k1) :: xs, (v2, k2) :: ys => by
      unfold mergeTerms
      split
      · simp only [List.map_cons, List.sum_cons, mergeTerms_sum w xs ((v2, k2) :: ys)]
        ring
      · simp only [List.map_cons, List.sum_cons, mergeTerms_sum w ((v1, k1) :: xs) ys]
        ring

omit [DecidableEq F] in
private theorem mergeSortTerms_sum (w : Var → F) : ∀ zs : List (Var × F),
    ((mergeSortTerms zs).map fun t => t.2 * w t.1).sum =
      (zs.map fun t => t.2 * w t.1).sum
  | [] => by simp [mergeSortTerms]
  | [_] => by simp [mergeSortTerms]
  | x :: y :: rest => by
      have hlen := splitTerms_lengths rest
      have hsp := splitTerms_sum w rest
      unfold mergeSortTerms
      simp only [mergeTerms_sum]
      rw [mergeSortTerms_sum w (x :: (splitTerms rest).1),
          mergeSortTerms_sum w (y :: (splitTerms rest).2)]
      simp only [List.map_cons, List.sum_cons]
      linear_combination hsp
termination_by zs => zs.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    omega

private theorem coalesceTerms_sum (w : Var → F) : ∀ zs : List (Var × F),
    ((coalesceTerms zs).map fun t => t.2 * w t.1).sum =
      (zs.map fun t => t.2 * w t.1).sum
  | [] => by simp [coalesceTerms]
  | [(_, _)] => by
      unfold coalesceTerms
      split
      · rename_i hk; subst hk; simp
      · rfl
  | (v1, k1) :: (v2, k2) :: rest => by
      unfold coalesceTerms
      split
      · rename_i heq; subst heq
        rw [coalesceTerms_sum w ((v1, k1 + k2) :: rest)]
        simp only [List.map_cons, List.sum_cons]
        ring
      · split
        · rename_i hk; subst hk
          rw [coalesceTerms_sum w ((v2, k2) :: rest)]
          simp only [List.map_cons, List.sum_cons, zero_mul, zero_add]
        · simp only [List.map_cons, List.sum_cons, coalesceTerms_sum w ((v2, k2) :: rest)]
termination_by zs => zs.length

theorem normalizeTerms_sum (w : Var → F) (ts : List (Var × F)) :
    ((normalizeTerms ts).map fun t => t.2 * w t.1).sum =
      (ts.map fun t => t.2 * w t.1).sum := by
  unfold normalizeTerms
  split
  · rfl
  · dsimp only
    split
    · rw [List.map_reverse, List.sum_reverse]
    · rw [coalesceTerms_sum, mergeSortTerms_sum]

omit [DecidableEq F] in
private theorem constVal?_denote (w : Var → F) :
    ∀ {e : ArithExpr F} {c : F}, constVal? e = some c → e.denote w = c
  | .const _, _, h => by simp only [constVal?, Option.some.injEq] at h; subst h; rfl
  | .var _, _, h => by cases h
  | .add _ _, _, h => by cases h
  | .sub _ _, _, h => by cases h
  | .mul _ _, _, h => by cases h

theorem collectAffineTerms_denote (w : Var → F) :
    ∀ {e : ArithExpr F} {scale : F} {ts : List (Var × F)} {k : F} {res : List (Var × F) × F},
      collectAffineTerms scale e ts k = some res →
      affineDenote w res = scale * e.denote w + affineDenote w (ts, k)
  | .const c, scale, ts, k, res, h => by
      simp only [collectAffineTerms, Option.some.injEq] at h
      subst h
      simp only [affineDenote, Scalar.Circuit.ArithExpr.denote]
      ring
  | .var v, scale, ts, k, res, h => by
      simp only [collectAffineTerms, Option.some.injEq] at h
      subst h
      split
      · rename_i hs; subst hs
        simp only [affineDenote, Scalar.Circuit.ArithExpr.denote, zero_mul, zero_add]
      · simp only [affineDenote, Scalar.Circuit.ArithExpr.denote, List.map_cons, List.sum_cons]
        ring
  | .add x y, scale, ts, k, res, h => by
      simp only [collectAffineTerms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ts1, k1⟩, hx, hy⟩ := h
      rw [collectAffineTerms_denote w hy, collectAffineTerms_denote w hx]
      simp only [Scalar.Circuit.ArithExpr.denote]
      ring
  | .sub x y, scale, ts, k, res, h => by
      simp only [collectAffineTerms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ts1, k1⟩, hx, hy⟩ := h
      rw [collectAffineTerms_denote w hy, collectAffineTerms_denote w hx]
      simp only [Scalar.Circuit.ArithExpr.denote]
      ring
  | .mul x y, scale, ts, k, res, h => by
      unfold collectAffineTerms at h
      cases hcx : constVal? x with
      | some c =>
        simp only [hcx] at h
        have hxden : x.denote w = c := constVal?_denote w hcx
        rw [collectAffineTerms_denote w h]
        change scale * c * y.denote w + affineDenote w (ts, k) =
          scale * (x.denote w * y.denote w) + affineDenote w (ts, k)
        rw [hxden]
        ring
      | none =>
        cases hcy : constVal? y with
        | some c =>
          simp only [hcx, hcy] at h
          have hyden : y.denote w = c := constVal?_denote w hcy
          rw [collectAffineTerms_denote w h]
          change scale * c * x.denote w + affineDenote w (ts, k) =
            scale * (x.denote w * y.denote w) + affineDenote w (ts, k)
          rw [hyden]
          ring
        | none =>
          simp only [hcx, hcy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨tx, cx⟩, hx, hstep⟩ := h
          have hdx := collectAffineTerms_denote w hx
          simp only [affineDenote, List.map_nil, List.sum_nil, zero_add, one_mul, add_zero] at hdx
          split at hstep
          · rename_i hempty
            have hnil : normalizeTerms tx = [] := List.isEmpty_iff.mp hempty
            have htx0 : (tx.map fun t => t.2 * w t.1).sum = 0 := by
              rw [← normalizeTerms_sum w tx, hnil]; rfl
            have hxeq : x.denote w = cx := hdx.symm.trans (by rw [htx0, zero_add])
            rw [collectAffineTerms_denote w hstep]
            change scale * cx * y.denote w + affineDenote w (ts, k) =
              scale * (x.denote w * y.denote w) + affineDenote w (ts, k)
            rw [hxeq]
            ring
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
            obtain ⟨⟨ty, cy⟩, hy, hstep2⟩ := hstep
            have hdy := collectAffineTerms_denote w hy
            simp only [affineDenote, List.map_nil, List.sum_nil, zero_add, one_mul, add_zero] at hdy
            split at hstep2
            · rename_i hempty
              have hnil : normalizeTerms ty = [] := List.isEmpty_iff.mp hempty
              have hty0 : (ty.map fun t => t.2 * w t.1).sum = 0 := by
                rw [← normalizeTerms_sum w ty, hnil]; rfl
              have hyeq : y.denote w = cy := hdy.symm.trans (by rw [hty0, zero_add])
              rw [collectAffineTerms_denote w hstep2]
              change scale * cy * x.denote w + affineDenote w (ts, k) =
                scale * (x.denote w * y.denote w) + affineDenote w (ts, k)
              rw [hyeq]
              ring
            · cases hstep2

theorem affineOf_denote (w : Var → F) {e : ArithExpr F} {a : List (Var × F) × F}
    (h : affineOf e = some a) : e.denote w = affineDenote w a := by
  unfold affineOf at h
  cases hc : collectAffineTerms 1 e [] 0 with
  | none => simp [hc] at h
  | some pair =>
      rcases pair with ⟨ts, k⟩
      simp only [hc, Option.some.injEq] at h
      subst h
      have hden := collectAffineTerms_denote w hc
      simp only [affineDenote, normalizeTerms_sum, List.map_nil, List.sum_nil,
        zero_add, one_mul, add_zero] at hden ⊢
      exact hden.symm

theorem isStrictAsc_gt_all {x : Var} :
    ∀ {xs : List Var}, isStrictAsc (x :: xs) = true → ∀ y ∈ xs, x < y
  | [], _, _, hy => by cases hy
  | z :: rest, h, y, hy => by
      simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h.1
      · exact Nat.lt_trans h.1 (isStrictAsc_gt_all h.2 y hy')

theorem isStrictAsc_nodup : ∀ {xs : List Var}, isStrictAsc xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: rest, h => by
      have hgt := isStrictAsc_gt_all h
      simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
      exact List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl x (hgt x hx), isStrictAsc_nodup h.2⟩

theorem uniformOf_sound {a : List (Var × F) × F} {vs : List Var} {r : F}
    (h : uniformOf a = some (vs, r)) :
    vs.Nodup ∧ ∀ w : Var → F, affineDenote w a = 0 → (vs.map w).sum = r := by
  unfold uniformOf at h
  cases ha : a.1 with
  | nil => simp [ha] at h
  | cons hd rest =>
    rcases hd with ⟨v0, k⟩
    simp only [ha] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hk, hall⟩, hasc⟩ := hcond
      refine ⟨isStrictAsc_nodup hasc, fun w hzero => ?_⟩
      unfold affineDenote at hzero
      rw [ha] at hzero
      have hfactor : ∀ ts : List (Var × F), (∀ t ∈ ts, t.2 = k) →
          (ts.map fun t => t.2 * w t.1).sum = k * ((ts.map Prod.fst).map w).sum := by
        intro ts hts
        induction ts with
        | nil => simp
        | cons t tl ih =>
            have htk : t.2 = k := hts t (List.mem_cons_self ..)
            have htl := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons, htk, htl, mul_add]
      have hsum := hfactor ((v0, k) :: rest) fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht'
        · rfl
        · exact hall t ht'
      rw [hsum] at hzero
      have hmul : k * (((v0, k) :: rest).map Prod.fst |>.map w).sum = -a.2 :=
        eq_neg_of_add_eq_zero_left hzero
      have := congrArg (· * k⁻¹) hmul
      rw [mul_comm k, mul_assoc, mul_inv_cancel₀ hk, mul_one] at this
      exact this
    · cases h

theorem peelScale_zero_iff (w : Var → F) :
    ∀ e : ArithExpr F, (peelScale e).denote w = 0 → e.denote w = 0
  | .const _ => id
  | .var _ => id
  | .add _ _ => id
  | .sub (.const c) x => by
      unfold peelScale
      split
      · rename_i hc
        have hc0 : c = 0 := beq_iff_eq.mp hc
        intro h
        have hx := peelScale_zero_iff w x h
        simp [Scalar.Circuit.ArithExpr.denote, hc0, hx]
      · exact id
  | .sub (.var _) _ => id
  | .sub (.add _ _) _ => id
  | .sub (.sub _ _) _ => id
  | .sub (.mul _ _) _ => id
  | .mul (.const k) x => by
      unfold peelScale
      split
      · intro h
        have hx := peelScale_zero_iff w x h
        simp [Scalar.Circuit.ArithExpr.denote, hx]
      · exact id
  | .mul (.var v) (.const k) => by
      unfold peelScale
      split
      · intro h
        have hx := peelScale_zero_iff w (.var v) h
        simp [Scalar.Circuit.ArithExpr.denote] at hx ⊢
        simp [hx]
      · exact id
  | .mul (.add a b) (.const k) => by
      unfold peelScale
      split
      · intro h
        have hx := peelScale_zero_iff w (.add a b) h
        change ArithExpr.denote w (.add a b) * k = 0
        rw [hx, zero_mul]
      · exact id
  | .mul (.sub a b) (.const k) => by
      unfold peelScale
      split
      · intro h
        have hx := peelScale_zero_iff w (.sub a b) h
        change ArithExpr.denote w (.sub a b) * k = 0
        rw [hx, zero_mul]
      · exact id
  | .mul (.mul a b) (.const k) => by
      unfold peelScale
      split
      · intro h
        have hx := peelScale_zero_iff w (.mul a b) h
        change ArithExpr.denote w (.mul a b) * k = 0
        rw [hx, zero_mul]
      · exact id
  | .mul (.var _) (.var _) => id
  | .mul (.var _) (.add _ _) => id
  | .mul (.var _) (.sub _ _) => id
  | .mul (.var _) (.mul _ _) => id
  | .mul (.add _ _) (.var _) => id
  | .mul (.add _ _) (.add _ _) => id
  | .mul (.add _ _) (.sub _ _) => id
  | .mul (.add _ _) (.mul _ _) => id
  | .mul (.sub _ _) (.var _) => id
  | .mul (.sub _ _) (.add _ _) => id
  | .mul (.sub _ _) (.sub _ _) => id
  | .mul (.sub _ _) (.mul _ _) => id
  | .mul (.mul _ _) (.var _) => id
  | .mul (.mul _ _) (.add _ _) => id
  | .mul (.mul _ _) (.sub _ _) => id
  | .mul (.mul _ _) (.mul _ _) => id

theorem peelScale_of_zero (w : Var → F) :
    ∀ e : ArithExpr F, e.denote w = 0 → (peelScale e).denote w = 0
  | .const _ => id
  | .var _ => id
  | .add _ _ => id
  | .sub (.const c) x => by
      unfold peelScale
      split
      · rename_i hc
        have hc0 : c = 0 := beq_iff_eq.mp hc
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote, hc0, zero_sub, neg_eq_zero] at h
        exact peelScale_of_zero w x h
      · exact id
  | .sub (.var _) _ => id
  | .sub (.add _ _) _ => id
  | .sub (.sub _ _) _ => id
  | .sub (.mul _ _) _ => id
  | .mul (.const k) x => by
      unfold peelScale
      split
      · rename_i hk
        have hk0 : k ≠ 0 := bne_iff_ne.mp hk
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote] at h
        exact peelScale_of_zero w x ((mul_eq_zero.mp h).resolve_left hk0)
      · exact id
  | .mul (.var v) (.const k) => by
      unfold peelScale
      split
      · rename_i hk
        have hk0 : k ≠ 0 := bne_iff_ne.mp hk
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote] at h
        exact peelScale_of_zero w (.var v) ((mul_eq_zero.mp h).resolve_right hk0)
      · exact id
  | .mul (.add a b) (.const k) => by
      unfold peelScale
      split
      · rename_i hk
        have hk0 : k ≠ 0 := bne_iff_ne.mp hk
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote] at h
        exact peelScale_of_zero w (.add a b) ((mul_eq_zero.mp h).resolve_right hk0)
      · exact id
  | .mul (.sub a b) (.const k) => by
      unfold peelScale
      split
      · rename_i hk
        have hk0 : k ≠ 0 := bne_iff_ne.mp hk
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote] at h
        exact peelScale_of_zero w (.sub a b) ((mul_eq_zero.mp h).resolve_right hk0)
      · exact id
  | .mul (.mul a b) (.const k) => by
      unfold peelScale
      split
      · rename_i hk
        have hk0 : k ≠ 0 := bne_iff_ne.mp hk
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote] at h
        exact peelScale_of_zero w (.mul a b) ((mul_eq_zero.mp h).resolve_right hk0)
      · exact id
  | .mul (.var _) (.var _) => id
  | .mul (.var _) (.add _ _) => id
  | .mul (.var _) (.sub _ _) => id
  | .mul (.var _) (.mul _ _) => id
  | .mul (.add _ _) (.var _) => id
  | .mul (.add _ _) (.add _ _) => id
  | .mul (.add _ _) (.sub _ _) => id
  | .mul (.add _ _) (.mul _ _) => id
  | .mul (.sub _ _) (.var _) => id
  | .mul (.sub _ _) (.add _ _) => id
  | .mul (.sub _ _) (.sub _ _) => id
  | .mul (.sub _ _) (.mul _ _) => id
  | .mul (.mul _ _) (.var _) => id
  | .mul (.mul _ _) (.add _ _) => id
  | .mul (.mul _ _) (.sub _ _) => id
  | .mul (.mul _ _) (.mul _ _) => id

private theorem sum_partition_pm {k0 : F} (hneq : k0 ≠ -k0) (w : Var → F) :
    ∀ ts : List (Var × F), (∀ t ∈ ts, t.2 = k0 ∨ t.2 = -k0) →
      (ts.map fun t => t.2 * w t.1).sum =
        k0 * (((ts.filter fun t => t.2 == k0).map Prod.fst).map w).sum -
        k0 * (((ts.filter fun t => t.2 == -k0).map Prod.fst).map w).sum
  | [], _ => by simp
  | (v, k) :: rest, hall => by
      have ih := sum_partition_pm hneq w rest (fun t ht => hall t (List.mem_cons_of_mem _ ht))
      rcases hall (v, k) (List.mem_cons_self ..) with hk | hk
      · dsimp only at hk; rw [hk]
        have h2 : (k0 == -k0) = false := by cases h : (k0 == -k0) <;> simp_all
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, h2, Bool.false_eq_true,
          List.map_cons, List.sum_cons, ih]
        ring
      · dsimp only at hk; rw [hk]
        have h1 : (-k0 == k0) = false := by cases h : (-k0 == k0) <;> simp_all [Ne.symm]
        simp only [List.filter_cons, h1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          List.map_cons, List.sum_cons, ih]
        ring

theorem semiUniformOf_sound {a : List (Var × F) × F} {p : Var} {C : List Var} {r : F}
    (h : semiUniformOf a = some (p, C, r)) :
    C.Nodup ∧ ∀ w : Var → F, affineDenote w a = 0 → w p - (C.map w).sum = r := by
  unfold semiUniformOf at h
  cases ha : a.1 with
  | nil => simp [ha] at h
  | cons hd rest =>
    rcases hd with ⟨v0, k0⟩
    simp only [ha] at h
    split at h
    · cases h
    · rename_i hne0
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne0
      obtain ⟨hk0, hneq⟩ := hne0
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        obtain ⟨hall, hasc⟩ := hcond
        have hndAll : (a.1.map Prod.fst).Nodup := ha ▸ isStrictAsc_nodup hasc
        have hpart : ∀ w : Var → F, (a.1.map fun t => t.2 * w t.1).sum =
            k0 * (((a.1.filter fun t => t.2 == k0).map Prod.fst).map w).sum -
            k0 * (((a.1.filter fun t => t.2 == -k0).map Prod.fst).map w).sum := by
          intro w
          rw [ha]
          exact sum_partition_pm hneq w ((v0, k0) :: rest) hall
        have h2 : (k0 == -k0) = false := by cases h' : (k0 == -k0) <;> simp_all
        have hsameEq : (((v0, k0) :: rest).filter fun t => t.2 == k0).map Prod.fst =
            v0 :: (rest.filter fun t => t.2 == k0).map Prod.fst := by
          simp
        have hoppEq : (((v0, k0) :: rest).filter fun t => t.2 == -k0).map Prod.fst =
            (rest.filter fun t => t.2 == -k0).map Prod.fst := by
          simp [h2]
        simp only [List.filter_cons, beq_self_eq_true, h2, Bool.false_eq_true, ↓reduceIte,
          List.map_cons] at h
        cases hrestSame : (rest.filter fun t => t.2 == k0).map Prod.fst with
        | nil =>
          cases hrestOpp : (rest.filter fun t => t.2 == -k0).map Prod.fst with
          | nil => simp [hrestSame, hrestOpp] at h
          | cons o0 orest =>
            simp only [hrestSame, hrestOpp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hsub : (o0 :: orest).Sublist (a.1.map Prod.fst) := by
              rw [ha, ← hrestOpp, ← hoppEq]; exact List.Sublist.map Prod.fst List.filter_sublist
            refine ⟨hndAll.sublist hsub, fun w hzero => ?_⟩
            unfold affineDenote at hzero
            rw [hpart w, ha, hsameEq, hoppEq, hrestSame, hrestOpp] at hzero
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hzero
            have hmul : k0 * (w v0 - (w o0 + (orest.map w).sum)) = -a.2 := by
              linear_combination hzero
            have hres := congrArg (· * k0⁻¹) hmul
            rw [mul_comm k0, mul_assoc, mul_inv_cancel₀ hk0, mul_one] at hres
            simpa [List.map_cons, List.sum_cons] using hres
        | cons s1 srest' =>
          cases hrestOpp : (rest.filter fun t => t.2 == -k0).map Prod.fst with
          | nil => simp [hrestSame, hrestOpp] at h
          | cons o0 orest =>
            cases orest with
            | nil =>
              simp only [hrestSame, hrestOpp, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hsub : (v0 :: s1 :: srest').Sublist (a.1.map Prod.fst) := by
                rw [ha, ← hrestSame, ← hsameEq]; exact List.Sublist.map Prod.fst List.filter_sublist
              refine ⟨hndAll.sublist hsub, fun w hzero => ?_⟩
              unfold affineDenote at hzero
              rw [hpart w, ha, hsameEq, hoppEq, hrestSame, hrestOpp] at hzero
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hzero
              have hmul : k0 * (w o0 - (w v0 + (w s1 + (srest'.map w).sum))) = a.2 := by
                linear_combination -hzero
              have hres := congrArg (· * k0⁻¹) hmul
              rw [mul_comm k0, mul_assoc, mul_inv_cancel₀ hk0, mul_one] at hres
              simpa [List.map_cons, List.sum_cons] using hres
            | cons _ _ => simp [hrestSame, hrestOpp] at h
      · cases h

theorem noRootFromAux_spec {r : F} :
    ∀ (len start : Nat), noRootFromAux r len (start : F) = true →
      ∀ m, start ≤ m → m < start + len → (m : F) ≠ r
  | 0, _, _, _, hlo, hhi => by omega
  | n + 1, start, h, m, hlo, hhi => by
      simp only [noRootFromAux, Bool.and_eq_true, bne_iff_ne] at h
      by_cases hm : m = start
      · subst hm; exact h.1
      · have hsucc : ((start + 1 : Nat) : F) = (start : F) + 1 := Nat.cast_succ start
        exact noRootFromAux_spec n (start + 1) (hsucc ▸ h.2) m (by omega) (by omega)

theorem noRootFrom_spec {start len m : Nat} {r : F}
    (h : noRootFrom start len r = true) (hlo : start ≤ m) (hhi : m < start + len) :
    (m : F) ≠ r :=
  noRootFromAux_spec len start h m hlo hhi

theorem sum_eq_card_bits {vs : List Var} {w : Var → F}
    (hnd : vs.Nodup) (hbits : ∀ v ∈ vs, w v = 0 ∨ w v = 1) :
    (vs.map w).sum = ((vs.toFinset.filter fun v => w v = 1).card : F) ∧
      (vs.toFinset.filter fun v => w v = 1).card ≤ vs.length := by
  have hbf : ∀ v ∈ vs.toFinset, w v = 0 ∨ w v = 1 :=
    fun v hv => hbits v (List.mem_toFinset.mp hv)
  refine ⟨?_, (Finset.card_filter_le _ _).trans (List.toFinset_card_le vs)⟩
  rw [← List.sum_toFinset _ hnd, finset_sum_bits hbf]

theorem sum_ne_of_one_mem {vs : List Var} {w : Var → F} {r : F} {x : Var}
    (hnd : vs.Nodup) (hbits : ∀ v ∈ vs, w v = 0 ∨ w v = 1)
    (hno : noRootFrom 1 vs.length r = true) (hx : x ∈ vs) (hx1 : w x = 1) :
    (vs.map w).sum ≠ r := by
  obtain ⟨hsum, hle⟩ := sum_eq_card_bits hnd hbits
  rw [hsum]
  have hmem : x ∈ vs.toFinset.filter (fun v => w v = 1) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hx1⟩
  have hpos : 1 ≤ (vs.toFinset.filter fun v => w v = 1).card :=
    Finset.one_le_card.mpr ⟨x, hmem⟩
  exact noRootFrom_spec hno hpos (by omega)

theorem sum_ne_of_two_mem {vs : List Var} {w : Var → F} {r : F} {x y : Var}
    (hnd : vs.Nodup) (hbits : ∀ v ∈ vs, w v = 0 ∨ w v = 1)
    (hno : noRootFrom 2 (vs.length - 1) r = true)
    (hx : x ∈ vs) (hy : y ∈ vs) (hne : x ≠ y) (hx1 : w x = 1) (hy1 : w y = 1) :
    (vs.map w).sum ≠ r := by
  obtain ⟨hsum, hle⟩ := sum_eq_card_bits hnd hbits
  rw [hsum]
  have hmx : x ∈ vs.toFinset.filter (fun v => w v = 1) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hx1⟩
  have hmy : y ∈ vs.toFinset.filter (fun v => w v = 1) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, hy1⟩
  have htwo : 2 ≤ (vs.toFinset.filter fun v => w v = 1).card :=
    Finset.one_lt_card.mpr ⟨x, hmx, y, hmy, hne⟩
  exact noRootFrom_spec hno htwo (by omega)

omit [Field F] [DecidableEq F] in
theorem intersectSorted_mem : ∀ {xs ys : List Var} {v : Var},
    v ∈ intersectSorted xs ys → v ∈ xs ∧ v ∈ ys
  | [], _, _, h => by simp [intersectSorted] at h
  | _ :: _, [], _, h => by simp [intersectSorted] at h
  | x :: xs, y :: ys, v, h => by
      unfold intersectSorted at h
      split at h
      · rename_i heq
        have hxy : x = y := beq_iff_eq.mp heq
        subst hxy
        rcases List.mem_cons.mp h with rfl | h'
        · exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
        · have ih := intersectSorted_mem h'
          exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩
      · split at h
        · have ih := intersectSorted_mem h
          exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
        · have ih := intersectSorted_mem h
          exact ⟨ih.1, List.mem_cons_of_mem _ ih.2⟩

omit [Field F] [DecidableEq F] in
theorem isSubsetSorted_sound : ∀ {xs ys : List Var},
    isSubsetSorted xs ys = true → ∀ v ∈ xs, v ∈ ys
  | [], _, _, _, hv => by cases hv
  | _ :: _, [], h, _, _ => by simp [isSubsetSorted] at h
  | x :: xs, y :: ys, h, v, hv => by
      unfold isSubsetSorted at h
      split at h
      · rename_i heq
        have hxy : x = y := beq_iff_eq.mp heq
        subst hxy
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (isSubsetSorted_sound h v hv')
      · split at h
        · exact List.mem_cons_of_mem _ (isSubsetSorted_sound h v hv)
        · cases h

omit [DecidableEq F] in
theorem boolSound_empty (w : Var → F) : BoolSound w {} := by
  intro v hv; simp at hv

omit [DecidableEq F] in
theorem forcedSound_empty (w : Var → F) : ForcedSound w {} := by
  intro v hv; simp at hv

omit [DecidableEq F] in
theorem exclSound_empty (w : Var → F) : ExclSound w {} := by
  intro x y hxy; simp at hxy

omit [DecidableEq F] in
theorem factsSound_empty (w : Var → F) : FactsSound w (Facts.empty : Facts F) where
  forced := forcedSound_empty w
  excl := exclSound_empty w
  impl := fun _ _ h => by simp [Facts.empty] at h
  clique := fun _ _ _ _ h => by simp [Facts.empty] at h
  cliqueMem := fun _ _ h => by simp [Facts.empty] at h
  fresh := fun _ _ h => by simp [Facts.empty] at h
  direct := fun _ _ h => by simp [Facts.empty] at h
  directList := fun _ h => by simp [Facts.empty] at h
  multiImpl := fun _ _ h => by simp [Facts.empty] at h

omit [DecidableEq F] in
theorem boolSound_insert {w : Var → F} {S : Std.HashSet Var} {v : Var}
    (hS : BoolSound w S) (hv : w v = 0 ∨ w v = 1) : BoolSound w (S.insert v) := by
  intro u hu
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
  rcases hu with rfl | hu'
  · exact hv
  · exact hS u hu'

omit [DecidableEq F] in
theorem forcedSound_insert {w : Var → F} {S : Std.HashSet Var} {v : Var}
    (hS : ForcedSound w S) (hv : w v = 0) : ForcedSound w (S.insert v) := by
  intro u hu
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
  rcases hu with rfl | hu'
  · exact hv
  · exact hS u hu'

omit [DecidableEq F] in
theorem exclSound_insert {w : Var → F} {S : Std.HashSet (Var × Var)} {x y : Var}
    (hS : ExclSound w S) (hxy : ¬ (w x = 1 ∧ w y = 1)) : ExclSound w (S.insert (x, y)) := by
  intro a b hab
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | hab'
  · exact hxy
  · exact hS a b hab'

omit [DecidableEq F] in
theorem implSound_insert {w : Var → F} {S : Std.HashSet (Var × Var)} {x y : Var}
    (hS : ImplSound w S) (hxy : w x = 1 → w y = 1) : ImplSound w (S.insert (x, y)) := by
  intro a b hab
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | hab'
  · exact hxy
  · exact hS a b hab'

omit [DecidableEq F] in
theorem forcedSound_insertAllVars {w : Var → F} {S : Std.HashSet Var} {vs : List Var}
    (hS : ForcedSound w S) (hvs : ∀ v ∈ vs, w v = 0) :
    ForcedSound w (insertAllVars S vs) := by
  unfold insertAllVars
  induction vs generalizing S with
  | nil => exact hS
  | cons v rest ih =>
      exact ih (forcedSound_insert hS (hvs v (List.mem_cons_self ..)))
        (fun u hu => hvs u (List.mem_cons_of_mem _ hu))

omit [DecidableEq F] in
theorem exclSound_insertAllPairs {w : Var → F} {S : Std.HashSet (Var × Var)} {xs ys : List Var}
    (hS : ExclSound w S) (hxy : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) :
    ExclSound w (insertAllPairs S xs ys) := by
  have inner : ∀ (x : Var) (zs : List Var) (T : Std.HashSet (Var × Var)),
      ExclSound w T → (∀ y ∈ zs, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) →
      ExclSound w (zs.foldl (fun acc2 y =>
        if x != y then (acc2.insert (x, y)).insert (y, x) else acc2) T) := by
    intro x zs
    induction zs with
    | nil => intro T hT _; exact hT
    | cons y zs' ihy =>
        intro T hT hx
        apply ihy
        · dsimp only
          split
          · rename_i hne
            have hne' : x ≠ y := bne_iff_ne.mp hne
            have hno := hx y (List.mem_cons_self ..) hne'
            exact exclSound_insert (exclSound_insert hT hno) (fun ⟨hy1, hx1⟩ => hno ⟨hx1, hy1⟩)
          · exact hT
        · intro z hz; exact hx z (List.mem_cons_of_mem _ hz)
  unfold insertAllPairs
  induction xs generalizing S with
  | nil => exact hS
  | cons x rest ih =>
      apply ih
      · exact inner x ys S hS (fun y hy => hxy x (List.mem_cons_self ..) y hy)
      · intro a ha b hb; exact hxy a (List.mem_cons_of_mem _ ha) b hb

omit [DecidableEq F] in
private theorem implSound_insertImplSet {w : Var → F} {S : Std.HashSet (Var × Var)}
    {cs : List Var} {p : Var} (hS : ImplSound w S) (hcs : ∀ c ∈ cs, w c = 1 → w p = 1) :
    ImplSound w (insertImplSet S cs p) := by
  unfold insertImplSet
  induction cs generalizing S with
  | nil => exact hS
  | cons c rest ih =>
      apply ih
      · dsimp only
        split
        · exact implSound_insert hS (hcs c (List.mem_cons_self ..))
        · exact hS
      · intro u hu; exact hcs u (List.mem_cons_of_mem _ hu)

omit [Field F] [DecidableEq F] in
private theorem mem_insertCliqueVars (cid : Nat) :
    ∀ (vs : List Var) (m : Std.HashMap Var (List Nat)) (x c : Nat),
      c ∈ (insertCliqueVars cid vs m).getD x [] →
      (c = cid ∧ x ∈ vs) ∨ c ∈ m.getD x []
  | [], _, _, _, h => Or.inr h
  | v :: rest, m, x, c, h => by
      unfold insertCliqueVars at h
      rcases mem_insertCliqueVars cid rest (m.insert v (cid :: m.getD v [])) x c h with
        ⟨rfl, hx⟩ | h'
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hx⟩
      · rw [Std.HashMap.getD_insert] at h'
        by_cases hxv : (v == x) = true
        · rw [if_pos hxv] at h'
          have hveq : v = x := beq_iff_eq.mp hxv
          subst hveq
          rcases List.mem_cons.mp h' with rfl | h''
          · exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
          · exact Or.inr h''
        · rw [if_neg hxv] at h'
          exact Or.inr h'

omit [Field F] [DecidableEq F] in
private theorem mem_insertCliqueVars_old (cid : Nat) :
    ∀ (vs : List Var) (m : Std.HashMap Var (List Nat)) (x c : Nat),
      c ∈ m.getD x [] → c ∈ (insertCliqueVars cid vs m).getD x []
  | [], _, _, _, h => h
  | v :: rest, m, x, c, h => by
      unfold insertCliqueVars
      apply mem_insertCliqueVars_old cid rest _ x c
      rw [Std.HashMap.getD_insert]
      by_cases hxv : (v == x) = true
      · rw [if_pos hxv]
        have hveq : v = x := beq_iff_eq.mp hxv
        subst hveq
        exact List.mem_cons_of_mem _ h
      · rw [if_neg hxv]; exact h

omit [Field F] [DecidableEq F] in
private theorem mem_insertCliqueVars_of_mem (cid : Nat) :
    ∀ (vs : List Var) (m : Std.HashMap Var (List Nat)) (x : Var),
      x ∈ vs → cid ∈ (insertCliqueVars cid vs m).getD x []
  | [], _, _, hx => by cases hx
  | v :: rest, m, x, hx => by
      unfold insertCliqueVars
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact mem_insertCliqueVars_old cid rest _ x cid (by
          rw [Std.HashMap.getD_insert]
          simp)
      · exact mem_insertCliqueVars_of_mem cid rest _ x hx'

omit [DecidableEq F] in
private theorem multiImplSound_insertMultiImpl {w : Var → F}
    {M : Std.HashMap Var (List (List Var))} {cs P : List Var}
    (hM : MultiImplSound w M) (hcs : ∀ c ∈ cs, w c = 1 → (P.map w).sum = 1) :
    MultiImplSound w (insertMultiImpl M cs P) := by
  unfold insertMultiImpl
  induction cs generalizing M with
  | nil => exact hM
  | cons c rest ih =>
      apply ih
      · dsimp only
        split
        · exact hM
        · intro v Q hQ hv1
          rw [Std.HashMap.getD_insert] at hQ
          by_cases hcv : (c == v) = true
          · rw [if_pos hcv] at hQ
            have hceq : c = v := beq_iff_eq.mp hcv
            subst hceq
            rcases List.mem_cons.mp hQ with rfl | hQ'
            · exact hcs c (List.mem_cons_self ..) hv1
            · exact hM c Q hQ' hv1
          · rw [if_neg hcv] at hQ
            exact hM v Q hQ hv1
      · intro u hu; exact hcs u (List.mem_cons_of_mem _ hu)

omit [DecidableEq F] in
theorem FactsSound.addForcedVars_sound {w : Var → F} {f : Facts F} {vs : List Var}
    (hf : FactsSound w f) (hvs : ∀ v ∈ vs, w v = 0) :
    FactsSound w (f.addForcedVars vs) :=
  { hf with forced := forcedSound_insertAllVars hf.forced hvs }

omit [DecidableEq F] in
theorem FactsSound.addExclPairs_sound {w : Var → F} {f : Facts F} {xs ys : List Var}
    (hf : FactsSound w f) (hxy : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) :
    FactsSound w (f.addExclPairs xs ys) :=
  { hf with excl := exclSound_insertAllPairs hf.excl hxy }

omit [DecidableEq F] in
theorem FactsSound.addImpls_sound {w : Var → F} {f : Facts F} {cs : List Var} {p : Var}
    (hf : FactsSound w f) (hcs : ∀ c ∈ cs, w c = 1 → w p = 1) :
    FactsSound w (f.addImpls cs p) :=
  { hf with impl := implSound_insertImplSet hf.impl hcs }

omit [DecidableEq F] in
theorem FactsSound.addClique_sound {w : Var → F} {f : Facts F} {vs : List Var}
    (hf : FactsSound w f) (hvs : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) :
    FactsSound w (f.addClique vs) := by
  unfold Facts.addClique
  split
  · exact hf
  · refine { hf with clique := ?_, cliqueMem := ?_, fresh := ?_ }
    · intro x y cid hne hx hy
      rcases mem_insertCliqueVars f.nextClique vs f.cliqueOf x cid hx with ⟨rfl, hx'⟩ | hx'
      · rcases mem_insertCliqueVars f.nextClique vs f.cliqueOf y f.nextClique hy with ⟨_, hy'⟩ | hy'
        · exact hvs x hx' y hy' hne
        · exact False.elim (Nat.lt_irrefl f.nextClique (hf.fresh y f.nextClique hy'))
      · rcases mem_insertCliqueVars f.nextClique vs f.cliqueOf y cid hy with ⟨rfl, _⟩ | hy'
        · exact False.elim (Nat.lt_irrefl f.nextClique (hf.fresh x f.nextClique hx'))
        · exact hf.clique x y cid hne hx' hy'
    · intro cid v hv
      dsimp only at hv
      rw [Std.HashMap.getD_insert] at hv
      by_cases hc : (f.nextClique == cid) = true
      · rw [if_pos hc] at hv
        have hceq : f.nextClique = cid := beq_iff_eq.mp hc
        subst hceq
        exact mem_insertCliqueVars_of_mem f.nextClique vs f.cliqueOf v hv
      · rw [if_neg hc] at hv
        exact mem_insertCliqueVars_old f.nextClique vs f.cliqueOf v cid (hf.cliqueMem cid v hv)
    · intro v cid hcid
      dsimp only at hcid ⊢
      rcases mem_insertCliqueVars f.nextClique vs f.cliqueOf v cid hcid with ⟨rfl, _⟩ | h'
      · omega
      · have := hf.fresh v cid h'; omega

omit [DecidableEq F] in
theorem FactsSound.addMultiImpls_sound {w : Var → F} {f : Facts F} {cs P : List Var}
    (hf : FactsSound w f) (hcs : ∀ c ∈ cs, w c = 1 → (P.map w).sum = 1) :
    FactsSound w (f.addMultiImpls cs P) := by
  unfold Facts.addMultiImpls
  split
  · exact hf
  · exact { hf with multiImpl := multiImplSound_insertMultiImpl hf.multiImpl hcs }

theorem FactsSound.addDirectBool_sound {w : Var → F} {f : Facts F} {a : List (Var × F) × F}
    (hf : FactsSound w f) (ha : affineDenote w a = 0 ∨ affineDenote w a = 1) :
    FactsSound w (f.addDirectBool a) := by
  unfold Facts.addDirectBool
  dsimp only
  split
  · exact hf
  · refine { hf with direct := ?_, directList := ?_ }
    · intro k x hx
      dsimp only at hx
      rw [Std.HashMap.getD_insert] at hx
      by_cases hk : (affineHash a == k) = true
      · rw [if_pos hk] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hf.direct (affineHash a) x hx'
      · rw [if_neg hk] at hx
        exact hf.direct k x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hf.directList x hx'

omit [DecidableEq F] in
theorem factsSound_ofDirectBool {w : Var → F}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))}
    {dbl : List (List (Var × F) × F)}
    (hdb : DirectBoolSound w db)
    (hdbl : ∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) :
    FactsSound w (Facts.ofDirectBool db dbl) where
  forced := forcedSound_empty w
  excl := exclSound_empty w
  impl := fun _ _ h => by simp [Facts.ofDirectBool, Facts.empty] at h
  clique := fun _ _ _ _ h => by simp [Facts.ofDirectBool, Facts.empty] at h
  cliqueMem := fun _ _ h => by simp [Facts.ofDirectBool, Facts.empty] at h
  fresh := fun _ _ h => by simp [Facts.ofDirectBool, Facts.empty] at h
  direct := hdb
  directList := hdbl
  multiImpl := fun _ _ h => by simp [Facts.ofDirectBool, Facts.empty] at h

theorem collectBoolVars_sound {cs : List (ArithExpr F)} {w : Var → F}
    (sat : Scalar.Circuit.Satisfies cs w) : BoolSound w (collectBoolVars cs) := by
  unfold collectBoolVars
  suffices ∀ (ds : List (ArithExpr F)) (acc : Std.HashSet Var),
      BoolSound w acc → Scalar.Circuit.Satisfies ds w →
      BoolSound w (ds.foldl (fun acc c =>
        match univarBoolVar c with | some v => acc.insert v | none => acc) acc) by
    exact this cs {} (boolSound_empty w) sat
  intro ds
  induction ds with
  | nil => intro acc hacc _; exact hacc
  | cons c rest ih =>
      intro acc hacc hsat
      apply ih
      · dsimp only
        cases hu : univarBoolVar c with
        | none => exact hacc
        | some v => exact boolSound_insert hacc (univarBoolVar_sound hu (hsat c (List.mem_cons_self ..)))
      · intro d hd; exact hsat d (List.mem_cons_of_mem _ hd)

private theorem monicAffine_denote {a : List (Var × F) × F} {k : F} {m : List (Var × F) × F}
    (h : monicAffine a = some (k, m)) (w : Var → F) :
    k ≠ 0 ∧ affineDenote w m = k⁻¹ * affineDenote w a := by
  unfold monicAffine at h
  cases ha : a.1 with
  | nil => simp [ha] at h
  | cons hd _ =>
    rcases hd with ⟨v0, k0⟩
    simp only [ha] at h
    split at h
    · cases h
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by intro hk; simp [hk] at hne, scaleAffine_denote w k0⁻¹ a⟩

private theorem directBoolSound_insert {w : Var → F}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))} {a : List (Var × F) × F}
    (hdb : DirectBoolSound w db) (ha : affineDenote w a = 0 ∨ affineDenote w a = 1) :
    DirectBoolSound w (insertDirectBoolMap db a) := by
  intro k x hx
  unfold insertDirectBoolMap at hx
  dsimp only at hx
  rw [Std.HashMap.getD_insert] at hx
  by_cases hk : (affineHash a == k) = true
  · rw [if_pos hk] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact hdb (affineHash a) x hx'
  · rw [if_neg hk] at hx
    exact hdb k x hx

private theorem insertDirectBoolPair_sound {w : Var → F}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))}
    {dbl : List (List (Var × F) × F)} {a : List (Var × F) × F}
    (hdb : DirectBoolSound w db)
    (hdbl : ∀ x ∈ dbl, affineDenote w x = 0 ∨ affineDenote w x = 1)
    (ha : affineDenote w a = 0 ∨ affineDenote w a = 1) :
    let res := insertDirectBoolPair db dbl a
    DirectBoolSound w res.1 ∧ ∀ x ∈ res.2.1, affineDenote w x = 0 ∨ affineDenote w x = 1 := by
  unfold insertDirectBoolPair
  dsimp only
  split
  · exact ⟨hdb, hdbl⟩
  · refine ⟨?_, ?_⟩
    · intro k x hx
      rw [Std.HashMap.getD_insert] at hx
      by_cases hk : (affineHash a == k) = true
      · rw [if_pos hk] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hdb (affineHash a) x hx'
      · rw [if_neg hk] at hx
        exact hdb k x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hdbl x hx'

private theorem checkDirectBoolMap_sound {w : Var → F}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))} {a : List (Var × F) × F}
    (hdb : DirectBoolSound w db) (h : checkDirectBoolMap db a = true) :
    affineDenote w a = 0 ∨ affineDenote w a = 1 := by
  unfold checkDirectBoolMap at h
  dsimp only at h
  split at h
  · rename_i h1
    obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp h1
    have hxa : x = a := of_decide_eq_true hxe
    exact hxa ▸ hdb (affineHash a) x hx
  · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp h
    have hxc : x = (negTerms a.1, 1 - a.2) := of_decide_eq_true hxe
    have hd := hdb (affineHash (negTerms a.1, 1 - a.2)) x hx
    rw [hxc] at hd
    have hrel : affineDenote w (negTerms a.1, 1 - a.2) = 1 - affineDenote w a := by
      unfold affineDenote; rw [negTerms_sum]; ring
    rw [hrel] at hd
    rcases hd with h0 | h1
    · exact Or.inr (by linear_combination -h0)
    · exact Or.inl (by linear_combination -h1)

private theorem recordDirectBoolOpt_sound {w : Var → F}
    {affA affB a : List (Var × F) × F}
    (h : recordDirectBoolOpt affA affB = some a)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    affineDenote w a = 0 ∨ affineDenote w a = 1 := by
  unfold recordDirectBoolOpt at h
  cases hmA : monicAffine affA with
  | none => simp [hmA] at h
  | some pA =>
    rcases pA with ⟨ka, mA⟩
    cases hmB : monicAffine affB with
    | none => simp [hmA, hmB] at h
    | some pB =>
      rcases pB with ⟨kb, mB⟩
      simp only [hmA, hmB] at h
      have hA := monicAffine_denote hmA w
      have hB := monicAffine_denote hmB w
      have hmprod : affineDenote w mA * affineDenote w mB = 0 := by
        rw [hA.2, hB.2]; linear_combination ka⁻¹ * kb⁻¹ * hprod
      split at h
      · rename_i hsame
        have h1 : mA.1 = mB.1 := of_decide_eq_true hsame
        split at h
        · rename_i hsub
          simp only [Option.some.injEq] at h; subst h
          have hsub' : mA.2 - mB.2 = 1 := beq_iff_eq.mp hsub
          have hrel : affineDenote w mB = affineDenote w mA - 1 := by
            unfold affineDenote; rw [h1]; linear_combination -hsub'
          rw [hrel] at hmprod
          rcases mul_eq_zero.mp hmprod with h0 | h1'
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1')
        · split at h
          · rename_i hsub
            simp only [Option.some.injEq] at h; subst h
            have hsub' : mB.2 - mA.2 = 1 := beq_iff_eq.mp hsub
            have hrel : affineDenote w mA = affineDenote w mB - 1 := by
              unfold affineDenote; rw [h1]; linear_combination -hsub'
            rw [hrel] at hmprod
            rcases mul_eq_zero.mp hmprod with h1' | h0
            · exact Or.inr (sub_eq_zero.mp h1')
            · exact Or.inl h0
          · cases h
      · cases h

private theorem recordDirectBoolMap_sound {w : Var → F}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))}
    {affA affB : List (Var × F) × F} (hdb : DirectBoolSound w db)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    DirectBoolSound w (recordDirectBoolMap db affA affB) := by
  unfold recordDirectBoolMap
  cases ho : recordDirectBoolOpt affA affB with
  | none => exact hdb
  | some a => exact directBoolSound_insert hdb (recordDirectBoolOpt_sound ho hprod)

private theorem addAff_denote (w : Var → F) (a b : List (Var × F) × F) :
    affineDenote w (addAff a b) = affineDenote w a + affineDenote w b := by
  unfold addAff affineDenote
  dsimp only
  rw [normalizeTerms_sum, List.map_append, List.sum_append]
  ring

omit [DecidableEq F] in
private theorem negAff_denote (w : Var → F) (a : List (Var × F) × F) :
    affineDenote w (negAff a) = -affineDenote w a := by
  unfold negAff affineDenote
  dsimp only
  rw [negTerms_sum]
  ring

private theorem canonAff_zero_iff (w : Var → F) (a : List (Var × F) × F) :
    affineDenote w (canonAff a) = 0 ↔ affineDenote w a = 0 := by
  unfold canonAff
  cases hm : monicAffine a with
  | none => rfl
  | some pm =>
    rcases pm with ⟨k, m⟩
    have hden := monicAffine_denote hm w
    rw [hden.2, mul_eq_zero]
    exact ⟨fun h => h.resolve_left (inv_ne_zero hden.1), Or.inr⟩

private theorem extractVarRoot_sound {aff : List (Var × F) × F} {v : Var} {r : F} {w : Var → F}
    (h : extractVarRoot aff = some (v, r)) (hz : affineDenote w aff = 0) : w v = r := by
  unfold extractVarRoot at h
  cases ha : aff.1 with
  | nil => simp [ha] at h
  | cons hd rest =>
    rcases hd with ⟨v0, k0⟩
    cases rest with
    | cons _ _ => simp [ha] at h
    | nil =>
      simp only [ha] at h
      split at h
      · cases h
      · rename_i hk0
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hne : k0 ≠ 0 := by intro hk; simp [hk] at hk0
        unfold affineDenote at hz
        rw [ha] at hz
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hz
        have hmul : k0 * w v0 = -aff.2 := eq_neg_of_add_eq_zero_left hz
        have hres := congrArg (· * k0⁻¹) hmul
        rw [mul_comm k0, mul_assoc, mul_inv_cancel₀ hne, mul_one] at hres
        exact hres

private theorem splitVarCoeff_sum (w : Var → F) (v : Var) :
    ∀ {ts : List (Var × F)} {kv : F} {rest' : List (Var × F)},
      splitVarCoeff v ts = some (kv, rest') →
      kv ≠ 0 ∧ (ts.map fun t => t.2 * w t.1).sum =
        kv * w v + (rest'.map fun t => t.2 * w t.1).sum
  | [], _, _, h => by simp [splitVarCoeff] at h
  | (u, k) :: rest, kv, rest', h => by
      unfold splitVarCoeff at h
      split at h
      · rename_i huv
        have heq : u = v := beq_iff_eq.mp huv
        subst heq
        split at h
        · cases h
        · rename_i hk0
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by intro hk; simp [hk] at hk0, by simp [List.map_cons, List.sum_cons]⟩
      · cases hrec : splitVarCoeff v rest with
        | none => simp [hrec] at h
        | some pair =>
          rcases pair with ⟨kv0, rest0⟩
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hne, hsum⟩ := splitVarCoeff_sum w v hrec
          refine ⟨hne, ?_⟩
          simp only [List.map_cons, List.sum_cons, hsum]
          ring

private theorem extractCascadeAff_sound {v : Var} {aff e : List (Var × F) × F} {w : Var → F}
    (h : extractCascadeAff v aff = some e) (hz : affineDenote w aff = 0) :
    w v = affineDenote w e := by
  unfold extractCascadeAff at h
  cases hsp : splitVarCoeff v aff.1 with
  | none => simp [hsp] at h
  | some pair =>
    rcases pair with ⟨kv, rest⟩
    simp only [hsp, Option.some.injEq] at h
    subst h
    obtain ⟨hne, hsum⟩ := splitVarCoeff_sum w v hsp
    unfold affineDenote at hz ⊢
    rw [hsum] at hz
    have hmap : ∀ ls : List (Var × F),
        ((ls.map fun t => (t.1, -t.2 * kv⁻¹)).map fun t => t.2 * w t.1).sum =
          -kv⁻¹ * (ls.map fun t => t.2 * w t.1).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons t tl ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring
    rw [hmap rest]
    have hmul : kv * w v = -((rest.map fun t => t.2 * w t.1).sum + aff.2) := by
      linear_combination hz
    have hres := congrArg (· * kv⁻¹) hmul
    rw [mul_comm kv, mul_assoc, mul_inv_cancel₀ hne, mul_one] at hres
    rw [hres]
    ring

private theorem affSubVar_denote (w : Var → F) (e : List (Var × F) × F) (v : Var) :
    affineDenote w (affSubVar e v) = affineDenote w e - w v := by
  unfold affSubVar affineDenote
  dsimp only
  rw [normalizeTerms_sum]
  simp only [List.map_cons, List.sum_cons]
  ring

private theorem affVarSub_denote (w : Var → F) (v : Var) (e : List (Var × F) × F) :
    affineDenote w (affVarSub v e) = w v - affineDenote w e := by
  unfold affVarSub affineDenote
  dsimp only
  rw [normalizeTerms_sum]
  simp only [List.map_cons, List.sum_cons, negTerms_sum]
  ring

private theorem isKnownBoolAff_sound {w : Var → F} {boolSet : Std.HashSet Var}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))} {e : List (Var × F) × F}
    (hb : BoolSound w boolSet) (hdb : DirectBoolSound w db)
    (h : isKnownBoolAff boolSet db e = true) :
    affineDenote w e = 0 ∨ affineDenote w e = 1 := by
  unfold isKnownBoolAff at h
  cases he : e.1 with
  | nil =>
    simp only [he, Bool.or_eq_true, beq_iff_eq] at h
    unfold affineDenote; rw [he]; simpa using h
  | cons hd rest =>
    rcases hd with ⟨u, k⟩
    cases rest with
    | cons _ _ =>
      simp only [he] at h
      exact checkDirectBoolMap_sound hdb h
    | nil =>
      simp only [he] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨hbu, ⟨rfl, he2⟩ | ⟨rfl, he2⟩⟩ := hc
        · unfold affineDenote; rw [he, he2]
          simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul] using hb u hbu
        · unfold affineDenote; rw [he, he2]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_one_mul]
          rcases hb u hbu with hu0 | hu1
          · right; rw [hu0]; ring
          · left; rw [hu1]; ring
      · exact checkDirectBoolMap_sound hdb h

private structure PreSound (w : Var → F) (st : PreState F) : Prop where
  bool : BoolSound w (PreState.boolSet st)
  direct : DirectBoolSound w (PreState.directBool st)
  directList : ∀ a ∈ PreState.directList st, affineDenote w a = 0 ∨ affineDenote w a = 1
  zGuard : ∀ k m, m ∈ (PreState.zeroGuards st).getD k [] → w k.1 = 0 ∨ affineDenote w m = 0
  oGuard : ∀ k m, m ∈ (PreState.oneGuards st).getD k [] → w k.1 = 1 ∨ affineDenote w m = 0
  casc : ∀ c ∈ PreState.cascades st,
    (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2
  linOk : ∀ a ∈ PreState.linAffs st, affineDenote w a = 0
  mulOk : ∀ p ∈ PreState.mulAffs st, affineDenote w p.1 * affineDenote w p.2 = 0

private theorem recordHalfGuard_sound {w : Var → F} {st : PreState F}
    {affV affOther : List (Var × F) × F} (hst : PreSound w st)
    (hprod : affineDenote w affV * affineDenote w affOther = 0) :
    PreSound w (recordHalfGuard st affV affOther) := by
  unfold recordHalfGuard
  cases hvr : extractVarRoot affV with
  | none => simp [hvr]; exact hst
  | some pair =>
    rcases pair with ⟨v, r⟩
    simp only [hvr]
    have hor : w v = r ∨ affineDenote w affOther = 0 := by
      rcases mul_eq_zero.mp hprod with hl | hr
      · exact Or.inl (extractVarRoot_sound hvr hl)
      · exact Or.inr hr
    by_cases hr0 : (r == 0) = true
    · rw [if_pos hr0]
      have hreq : r = 0 := beq_iff_eq.mp hr0
      rw [hreq] at hor
      let st1 : PreState F :=
        match monicAffine affOther with
        | some (_, m) =>
            let key := (v, varsListHash m.1)
            let bs :=
              if ((PreState.oneGuards st).getD key []).any (fun m2 => decide (m.1 = m2.1) && m.2 != m2.2) then
                (PreState.boolSet st).insert v
              else PreState.boolSet st
            PreState.mk bs (PreState.directBool st) (PreState.directList st)
              ((PreState.zeroGuards st).insert key (m :: (PreState.zeroGuards st).getD key []))
              (PreState.oneGuards st) (PreState.cascades st) (PreState.linAffs st) (PreState.mulAffs st)
        | none => st
      have hst1 : PreSound w st1 := by
        dsimp only [st1]
        cases hm : monicAffine affOther with
        | none => simp [hm]; exact hst
        | some pm =>
          rcases pm with ⟨km, m⟩
          simp only [hm]
          have hmden := monicAffine_denote hm w
          have horm : w v = 0 ∨ affineDenote w m = 0 := by
            rcases hor with hv0 | ho0
            · exact Or.inl hv0
            · exact Or.inr (by rw [hmden.2, ho0, mul_zero])
          refine { hst with bool := ?_, zGuard := ?_ }
          · dsimp only
            split
            · rename_i hmatch
              obtain ⟨m2, hm2mem, hm2cond⟩ := List.any_eq_true.mp hmatch
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hm2cond
              have h1 := hst.oGuard (v, varsListHash m.1) m2 hm2mem
              dsimp only at h1
              apply boolSound_insert hst.bool
              rcases horm with hv0 | hm0
              · exact Or.inl hv0
              · rcases h1 with hv1 | hm20
                · exact Or.inr hv1
                · exfalso
                  have hce : m.2 = m2.2 := by
                    unfold affineDenote at hm0 hm20
                    rw [hm2cond.1] at hm0
                    linear_combination hm0 - hm20
                  exact hm2cond.2 hce
            · exact hst.bool
          · intro k x hx
            dsimp only at hx
            rw [Std.HashMap.getD_insert] at hx
            by_cases hk : ((v, varsListHash m.1) == k) = true
            · rw [if_pos hk] at hx
              have hkeq : (v, varsListHash m.1) = k := beq_iff_eq.mp hk
              rw [← hkeq]
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact horm
              · exact hst.zGuard (v, varsListHash m.1) x hx'
            · rw [if_neg hk] at hx
              exact hst.zGuard k x hx
      change PreSound w (if !(PreState.boolSet st1).contains v then
        match extractCascadeAff v affOther with
        | some e => PreState.mk (PreState.boolSet st1) (PreState.directBool st1) (PreState.directList st1)
            (PreState.zeroGuards st1) (PreState.oneGuards st1) ((v, false, e) :: PreState.cascades st1)
            (PreState.linAffs st1) (PreState.mulAffs st1)
        | none => st1
        else st1)
      split
      · cases hcasc : extractCascadeAff v affOther with
        | none => simp [hcasc]; exact hst1
        | some e =>
          simp only [hcasc]
          refine { hst1 with casc := ?_ }
          intro c hc
          dsimp only at hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · dsimp only
            rcases hor with hv0 | ho0
            · exact Or.inl hv0
            · exact Or.inr (extractCascadeAff_sound hcasc ho0)
          · exact hst1.casc c hc'
      · exact hst1
    · rw [if_neg hr0]
      by_cases hr1 : (r == 1) = true
      · rw [if_pos hr1]
        have hreq : r = 1 := beq_iff_eq.mp hr1
        rw [hreq] at hor
        let st1 : PreState F :=
          match monicAffine affOther with
          | some (_, m) =>
              let key := (v, varsListHash m.1)
              let bs :=
                if ((PreState.zeroGuards st).getD key []).any (fun m1 => decide (m.1 = m1.1) && m.2 != m1.2) then
                  (PreState.boolSet st).insert v
                else PreState.boolSet st
              PreState.mk bs (PreState.directBool st) (PreState.directList st) (PreState.zeroGuards st)
                ((PreState.oneGuards st).insert key (m :: (PreState.oneGuards st).getD key []))
                (PreState.cascades st) (PreState.linAffs st) (PreState.mulAffs st)
          | none => st
        have hst1 : PreSound w st1 := by
          dsimp only [st1]
          cases hm : monicAffine affOther with
          | none => simp [hm]; exact hst
          | some pm =>
            rcases pm with ⟨km, m⟩
            simp only [hm]
            have hmden := monicAffine_denote hm w
            have horm : w v = 1 ∨ affineDenote w m = 0 := by
              rcases hor with hv1 | ho0
              · exact Or.inl hv1
              · exact Or.inr (by rw [hmden.2, ho0, mul_zero])
            refine { hst with bool := ?_, oGuard := ?_ }
            · dsimp only
              split
              · rename_i hmatch
                obtain ⟨m1, hm1mem, hm1cond⟩ := List.any_eq_true.mp hmatch
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hm1cond
                have h0 := hst.zGuard (v, varsListHash m.1) m1 hm1mem
                dsimp only at h0
                apply boolSound_insert hst.bool
                rcases horm with hv1 | hm0
                · exact Or.inr hv1
                · rcases h0 with hv0 | hm10
                  · exact Or.inl hv0
                  · exfalso
                    have hce : m.2 = m1.2 := by
                      unfold affineDenote at hm0 hm10
                      rw [hm1cond.1] at hm0
                      linear_combination hm0 - hm10
                    exact hm1cond.2 hce
              · exact hst.bool
            · intro k x hx
              dsimp only at hx
              rw [Std.HashMap.getD_insert] at hx
              by_cases hk : ((v, varsListHash m.1) == k) = true
              · rw [if_pos hk] at hx
                have hkeq : (v, varsListHash m.1) = k := beq_iff_eq.mp hk
                rw [← hkeq]
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact horm
                · exact hst.oGuard (v, varsListHash m.1) x hx'
              · rw [if_neg hk] at hx
                exact hst.oGuard k x hx
        change PreSound w (if !(PreState.boolSet st1).contains v then
          match extractCascadeAff v affOther with
          | some e => PreState.mk (PreState.boolSet st1) (PreState.directBool st1) (PreState.directList st1)
              (PreState.zeroGuards st1) (PreState.oneGuards st1) ((v, true, e) :: PreState.cascades st1)
              (PreState.linAffs st1) (PreState.mulAffs st1)
          | none => st1
          else st1)
        split
        · cases hcasc : extractCascadeAff v affOther with
          | none => simp [hcasc]; exact hst1
          | some e =>
            simp only [hcasc]
            refine { hst1 with casc := ?_ }
            intro c hc
            dsimp only at hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · dsimp only
              rcases hor with hv1 | ho0
              · exact Or.inl hv1
              · exact Or.inr (extractCascadeAff_sound hcasc ho0)
            · exact hst1.casc c hc'
        · exact hst1
      · rw [if_neg hr1]; exact hst

private theorem recordPreNonMul_sound {w : Var → F} {st : PreState F} {e : ArithExpr F}
    (hst : PreSound w st) (he : e.denote w = 0) : PreSound w (recordPreNonMul st e) := by
  unfold recordPreNonMul
  cases haff : affineOf e with
  | none => simp [haff]; exact hst
  | some aff =>
    simp only [haff]
    refine { hst with linOk := ?_ }
    intro a ha
    dsimp only at ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (affineOf_denote w haff).symm.trans he
    · exact hst.linOk a ha'

private theorem recordPreDirect_sound {w : Var → F} {st : PreState F}
    {affA affB : List (Var × F) × F} (hst : PreSound w st)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    PreSound w (recordPreDirect st affA affB) := by
  have hmul : ∀ p ∈ (affA, affB) :: PreState.mulAffs st, affineDenote w p.1 * affineDenote w p.2 = 0 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hprod
    · exact hst.mulOk p hp'
  unfold recordPreDirect
  cases ho : recordDirectBoolOpt affA affB with
  | none => exact { hst with mulOk := hmul }
  | some a =>
    have hdb := insertDirectBoolPair_sound hst.direct hst.directList (recordDirectBoolOpt_sound ho hprod)
    exact { hst with direct := hdb.1, directList := hdb.2, mulOk := hmul }

private theorem recordPreConstraint_sound {w : Var → F} {st : PreState F} {c : ArithExpr F}
    (hst : PreSound w st) (hc : c.denote w = 0) : PreSound w (recordPreConstraint st c) := by
  have hc' : (peelScale c).denote w = 0 := peelScale_of_zero w c hc
  unfold recordPreConstraint
  dsimp only
  let st0 : PreState F :=
    match univarBoolVar c with
    | some v => PreState.mk ((PreState.boolSet st).insert v) (PreState.directBool st) (PreState.directList st)
        (PreState.zeroGuards st) (PreState.oneGuards st) (PreState.cascades st) (PreState.linAffs st) (PreState.mulAffs st)
    | none => st
  have hst0 : PreSound w st0 := by
    dsimp only [st0]
    cases hu : univarBoolVar c with
    | none => exact hst
    | some v => exact { hst with bool := boolSound_insert hst.bool (univarBoolVar_sound hu hc) }
  change PreSound w (match peelScale c with
    | .mul lhs rhs =>
        match affineOf lhs, affineOf rhs with
        | some affA, some affB =>
            if affA.1.isEmpty then
              if affA.2 != 0 then
                PreState.mk (PreState.boolSet st0) (PreState.directBool st0) (PreState.directList st0)
                  (PreState.zeroGuards st0) (PreState.oneGuards st0) (PreState.cascades st0)
                  (affB :: PreState.linAffs st0) (PreState.mulAffs st0)
              else st0
            else if affB.1.isEmpty then
              if affB.2 != 0 then
                PreState.mk (PreState.boolSet st0) (PreState.directBool st0) (PreState.directList st0)
                  (PreState.zeroGuards st0) (PreState.oneGuards st0) (PreState.cascades st0)
                  (affA :: PreState.linAffs st0) (PreState.mulAffs st0)
              else st0
            else
              let st1 := recordPreDirect st0 affA affB
              let st2 := recordHalfGuard st1 affA affB
              recordHalfGuard st2 affB affA
        | _, _ => st0
    | _ => recordPreNonMul st0 (peelScale c))
  cases hpeel : peelScale c with
  | mul lhs rhs =>
    simp only [hpeel]
    rw [hpeel] at hc'
    simp only [Scalar.Circuit.ArithExpr.denote] at hc'
    cases haffA : affineOf lhs with
    | none => simp [haffA]; exact hst0
    | some affA =>
      cases haffB : affineOf rhs with
      | none => simp [haffA, haffB]; exact hst0
      | some affB =>
        simp only [haffA, haffB]
        have hprod : affineDenote w affA * affineDenote w affB = 0 := by
          rw [← affineOf_denote w haffA, ← affineOf_denote w haffB]; exact hc'
        split
        · rename_i heA
          split
          · rename_i hneA
            have hA0 : affA.1 = [] := List.isEmpty_iff.mp heA
            have hne : affA.2 ≠ 0 := bne_iff_ne.mp hneA
            have hAeq : affineDenote w affA = affA.2 := by simp [affineDenote, hA0]
            rw [hAeq] at hprod
            have hB0 := (mul_eq_zero.mp hprod).resolve_left hne
            refine { hst0 with linOk := ?_ }
            intro a ha; dsimp only at ha
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact hB0
            · exact hst0.linOk a ha'
          · exact hst0
        · split
          · rename_i heB
            split
            · rename_i hneB
              have hB0 : affB.1 = [] := List.isEmpty_iff.mp heB
              have hne : affB.2 ≠ 0 := bne_iff_ne.mp hneB
              have hBeq : affineDenote w affB = affB.2 := by simp [affineDenote, hB0]
              rw [hBeq] at hprod
              have hA0 := (mul_eq_zero.mp hprod).resolve_right hne
              refine { hst0 with linOk := ?_ }
              intro a ha; dsimp only at ha
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact hA0
              · exact hst0.linOk a ha'
            · exact hst0
          · have hst1 := recordPreDirect_sound hst0 hprod
            have hst2 := recordHalfGuard_sound hst1 hprod
            exact recordHalfGuard_sound hst2 (by rw [mul_comm]; exact hprod)
  | const _ | var _ | add _ _ | sub _ _ =>
    simp only [hpeel]
    exact recordPreNonMul_sound hst0 (hpeel ▸ hc')

private theorem cascadePass_sound {w : Var → F} :
    ∀ (cands rem : List (Var × Bool × (List (Var × F) × F)))
      (boolSet : Std.HashSet Var)
      (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
      (dbl : List (List (Var × F) × F)) (changed : Bool),
      BoolSound w boolSet → DirectBoolSound w db →
      (∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) →
      (∀ c ∈ cands, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2) →
      (∀ c ∈ rem, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2) →
      let res := cascadePass boolSet db dbl cands rem changed
      BoolSound w res.1 ∧ DirectBoolSound w res.2.1 ∧
        (∀ a ∈ res.2.2.1, affineDenote w a = 0 ∨ affineDenote w a = 1) ∧
        ∀ c ∈ res.2.2.2.1, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2
  | [], rem, boolSet, db, dbl, changed, hb, hdb, hdbl, _, hrem => ⟨hb, hdb, hdbl, hrem⟩
  | (v, isOne, e) :: rest, rem, boolSet, db, dbl, changed, hb, hdb, hdbl, hcands, hrem => by
      dsimp only [cascadePass]
      have hcur := hcands (v, isOne, e) (List.mem_cons_self ..)
      have hrest : ∀ c ∈ rest, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2 :=
        fun c hc => hcands c (List.mem_cons_of_mem _ hc)
      by_cases hk : isKnownBoolAff boolSet db e = true
      · rw [if_pos hk]
        have he01 := isKnownBoolAff_sound hb hdb hk
        dsimp only at hcur
        have hv01 : w v = 0 ∨ w v = 1 := by
          cases isOne with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcur
            rcases hcur with hv0 | hve
            · exact Or.inl hv0
            · rw [hve]; exact he01
          | true =>
            simp only [↓reduceIte] at hcur
            rcases hcur with hv1 | hve
            · exact Or.inr hv1
            · rw [hve]; exact he01
        have hder01 : affineDenote w (if isOne then affVarSub v e else affSubVar e v) = 0 ∨
            affineDenote w (if isOne then affVarSub v e else affSubVar e v) = 1 := by
          cases isOne with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcur ⊢
            rw [affSubVar_denote]
            rcases hcur with hv0 | hve
            · rw [hv0, sub_zero]; exact he01
            · rw [hve, sub_self]; exact Or.inl rfl
          | true =>
            simp only [↓reduceIte] at hcur ⊢
            rw [affVarSub_denote]
            rcases hcur with hv1 | hve
            · rw [hv1]
              rcases he01 with h0 | h1
              · rw [h0, sub_zero]; exact Or.inr rfl
              · rw [h1, sub_self]; exact Or.inl rfl
            · rw [hve, sub_self]; exact Or.inl rfl
        have hdb' := insertDirectBoolPair_sound hdb hdbl hder01
        exact cascadePass_sound rest rem (boolSet.insert v) _ _ true
          (boolSound_insert hb hv01) hdb'.1 hdb'.2 hrest hrem
      · rw [if_neg hk]
        exact cascadePass_sound rest ((v, isOne, e) :: rem) boolSet db dbl changed hb hdb hdbl hrest
          (fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hcur
            · exact hrem c hc')

private theorem runCascades_sound {w : Var → F} :
    ∀ (fuel : Nat) (boolSet : Std.HashSet Var)
      (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
      (dbl : List (List (Var × F) × F))
      (cands : List (Var × Bool × (List (Var × F) × F))),
      BoolSound w boolSet → DirectBoolSound w db →
      (∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) →
      (∀ c ∈ cands, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2) →
      let res := runCascades fuel boolSet db dbl cands
      BoolSound w res.1 ∧ DirectBoolSound w res.2.1 ∧
        (∀ a ∈ res.2.2.1, affineDenote w a = 0 ∨ affineDenote w a = 1) ∧
        ∀ c ∈ res.2.2.2, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2
  | 0, _, _, _, _, hb, hdb, hdbl, hcands => ⟨hb, hdb, hdbl, hcands⟩
  | _ + 1, _, _, _, [], hb, hdb, hdbl, hcands => ⟨hb, hdb, hdbl, hcands⟩
  | fuel + 1, boolSet, db, dbl, c :: rest, hb, hdb, hdbl, hcands => by
      unfold runCascades
      have hpass := cascadePass_sound (c :: rest) [] boolSet db dbl false hb hdb hdbl hcands
        (fun _ h => by cases h)
      dsimp only at hpass ⊢
      split
      · exact runCascades_sound fuel _ _ _ _ hpass.1 hpass.2.1 hpass.2.2.1 hpass.2.2.2
      · exact ⟨hpass.1, hpass.2.1, hpass.2.2.1, hpass.2.2.2⟩

private structure PreResultSound (w : Var → F) (r : PreResult F) : Prop where
  bool : BoolSound w (PreResult.boolSet r)
  direct : DirectBoolSound w (PreResult.directBool r)
  directList : ∀ a ∈ PreResult.directList r, affineDenote w a = 0 ∨ affineDenote w a = 1
  casc : ∀ c ∈ PreResult.cascades r,
    (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2
  linOk : ∀ a ∈ PreResult.linAffs r, affineDenote w a = 0
  mulOk : ∀ p ∈ PreResult.mulAffs r, affineDenote w p.1 * affineDenote w p.2 = 0

private theorem collectBoolAndPre_sound {cs : List (ArithExpr F)} {w : Var → F}
    (sat : Scalar.Circuit.Satisfies cs w) :
    PreResultSound w (collectBoolAndPre cs) := by
  unfold collectBoolAndPre
  dsimp only
  let init : PreState F := PreState.mk {} {} [] {} {} [] [] []
  have hfold : ∀ (ds : List (ArithExpr F)) (acc : PreState F),
      PreSound w acc → Scalar.Circuit.Satisfies ds w →
      PreSound w (ds.foldl recordPreConstraint acc) := by
    intro ds
    induction ds with
    | nil => intro acc hacc _; exact hacc
    | cons c rest ih =>
        intro acc hacc hsat
        exact ih _ (recordPreConstraint_sound hacc (hsat c (List.mem_cons_self ..)))
          (fun d hd => hsat d (List.mem_cons_of_mem _ hd))
  have hinit : PreSound w init :=
    { bool := boolSound_empty w
      direct := fun _ _ h => by simp [init] at h
      directList := fun _ h => by cases h
      zGuard := fun _ _ h => by simp [init] at h
      oGuard := fun _ _ h => by simp [init] at h
      casc := fun _ h => by cases h
      linOk := fun _ h => by cases h
      mulOk := fun _ h => by cases h }
  have hst := hfold cs init hinit sat
  have hcas := runCascades_sound (min (PreState.cascades (cs.foldl recordPreConstraint init)).length 128)
    _ _ _ _ hst.bool hst.direct hst.directList hst.casc
  exact {
    bool := hcas.1
    direct := hcas.2.1
    directList := hcas.2.2.1
    casc := hcas.2.2.2
    linOk := hst.linOk
    mulOk := hst.mulOk }

omit [DecidableEq F] in
private theorem sum_eq_of_mem_pairwiseOrtho {w : Var → F} :
    ∀ {xs : List (List (Var × F) × F)} {x : List (Var × F) × F},
      PairwiseOrtho w xs → x ∈ xs → affineDenote w x ≠ 0 →
      (xs.map (affineDenote w)).sum = affineDenote w x
  | [], _, _, hx, _ => by cases hx
  | a :: rest, x, ⟨ha, hrest⟩, hx, hne => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hrest0 : (rest.map (affineDenote w)).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact (ha z hz).resolve_left hne
        rw [hrest0, add_zero]
      · have ha0 : affineDenote w a = 0 := (ha x hx').resolve_right hne
        rw [ha0, zero_add]
        exact sum_eq_of_mem_pairwiseOrtho hrest hx' hne

private theorem pairwiseOrtho_cons {w : Var → F}
    {xs : List (List (Var × F) × F)} {P b : List (Var × F) × F}
    (ho : PairwiseOrtho w xs)
    (hsum : affineDenote w P = (xs.map (affineDenote w)).sum)
    (hor : affineDenote w P = 0 ∨ affineDenote w b = 0) :
    PairwiseOrtho w (b :: xs) ∧
      affineDenote w (addAff P b) = ((b :: xs).map (affineDenote w)).sum := by
  refine ⟨⟨?_, ho⟩, ?_⟩
  · intro y hy
    by_cases hb0 : affineDenote w b = 0
    · exact Or.inl hb0
    · have hP0 : affineDenote w P = 0 := hor.resolve_right hb0
      right
      by_contra hyne
      have hyeq := sum_eq_of_mem_pairwiseOrtho ho hy hyne
      exact hyne (hyeq.symm.trans (hsum.symm.trans hP0))
  · rw [addAff_denote, hsum, List.map_cons, List.sum_cons, add_comm]

omit [DecidableEq F] in
private theorem pairwiseOrtho_mem_eq_zero_or_sum {w : Var → F}
    {xs : List (List (Var × F) × F)} {P x : List (Var × F) × F}
    (ho : PairwiseOrtho w xs)
    (hsum : affineDenote w P = (xs.map (affineDenote w)).sum)
    (hx : x ∈ xs) :
    affineDenote w x = 0 ∨ affineDenote w x = affineDenote w P := by
  by_cases hx0 : affineDenote w x = 0
  · exact Or.inl hx0
  · exact Or.inr ((sum_eq_of_mem_pairwiseOrtho ho hx hx0).symm.trans hsum.symm)

omit [DecidableEq F] in
private theorem pairwiseOrtho_map_negAff {w : Var → F} :
    ∀ {xs : List (List (Var × F) × F)},
      PairwiseOrtho w xs → PairwiseOrtho w (xs.map negAff)
  | [], _ => trivial
  | a :: rest, ⟨ha, hrest⟩ => by
      refine ⟨?_, pairwiseOrtho_map_negAff hrest⟩
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rw [negAff_denote, negAff_denote, neg_eq_zero, neg_eq_zero]
      exact ha z hz

omit [DecidableEq F] in
private theorem map_negAff_sum (w : Var → F) :
    ∀ xs : List (List (Var × F) × F),
      ((xs.map negAff).map (affineDenote w)).sum = -(xs.map (affineDenote w)).sum
  | [] => by simp
  | x :: rest => by
      simp only [List.map_cons, List.sum_cons, negAff_denote, map_negAff_sum w rest]
      ring

private theorem orientedEdgesOf_sound {w : Var → F} {affA affB : List (Var × F) × F}
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    ∀ e ∈ orientedEdgesOf affA affB, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0 := by
  have hor : affineDenote w (canonAff affA) = 0 ∨ affineDenote w (canonAff affB) = 0 := by
    rcases mul_eq_zero.mp hprod with hl | hr
    · exact Or.inl ((canonAff_zero_iff w affA).mpr hl)
    · exact Or.inr ((canonAff_zero_iff w affB).mpr hr)
  intro e he
  unfold orientedEdgesOf at he
  have hmem := (List.mem_filter.mp he).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [negAff_denote, neg_eq_zero]
  · exact hor
  · exact hor
  · exact hor
  · exact hor
  · exact hor.symm
  · exact hor.symm
  · exact hor.symm
  · exact hor.symm

private theorem allOrientedEdges_sound {w : Var → F}
    {mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))}
    (hmul : ∀ p ∈ mulAffs, affineDenote w p.1 * affineDenote w p.2 = 0) :
    ∀ e ∈ allOrientedEdges mulAffs, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0 := by
  unfold allOrientedEdges
  suffices ∀ (ms : List ((List (Var × F) × F) × (List (Var × F) × F)))
      (acc : List ((List (Var × F) × F) × (List (Var × F) × F))),
      (∀ p ∈ ms, affineDenote w p.1 * affineDenote w p.2 = 0) →
      (∀ e ∈ acc, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) →
      ∀ e ∈ ms.foldl (fun acc p => orientedEdgesOf p.1 p.2 ++ acc) acc,
        affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0 by
    exact this mulAffs [] hmul (fun _ h => by cases h)
  intro ms
  induction ms with
  | nil => intro acc _ hacc; exact hacc
  | cons p rest ih =>
      intro acc hms hacc
      apply ih (orientedEdgesOf p.1 p.2 ++ acc)
        (fun q hq => hms q (List.mem_cons_of_mem _ hq))
      intro e he
      rcases List.mem_append.mp he with he1 | he2
      · exact orientedEdgesOf_sound (hms p (List.mem_cons_self ..)) e he1
      · exact hacc e he2

private theorem buildPrefixEdgeMap_sound {w : Var → F}
    {edges : List ((List (Var × F) × F) × (List (Var × F) × F))}
    (hedges : ∀ e ∈ edges, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) :
    EdgeMapSound w (buildPrefixEdgeMap edges) := by
  unfold buildPrefixEdgeMap
  suffices ∀ (es : List ((List (Var × F) × F) × (List (Var × F) × F)))
      (acc : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))),
      (∀ e ∈ es, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) →
      EdgeMapSound w acc → EdgeMapSound w (es.foldl insertPrefixEdge acc) by
    exact this edges {} hedges (fun _ _ h => by simp at h)
  intro es
  induction es with
  | nil => intro acc _ hacc; exact hacc
  | cons e rest ih =>
      intro acc hes hacc
      apply ih _ (fun x hx => hes x (List.mem_cons_of_mem _ hx))
      intro k x hx
      unfold insertPrefixEdge at hx
      dsimp only at hx
      rw [Std.HashMap.getD_insert] at hx
      by_cases hk : (affineHash e.1 == k) = true
      · rw [if_pos hk] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hes x (List.mem_cons_self ..)
        · exact hacc (affineHash e.1) x hx'
      · rw [if_neg hk] at hx
        exact hacc k x hx

omit [Field F] [DecidableEq F] in
private theorem chooseBestAux_mem {α : Type} (score : α → Nat) :
    ∀ (xs : List α) (best : α) (bestS : Nat),
      chooseBestAux score best bestS xs = best ∨ chooseBestAux score best bestS xs ∈ xs
  | [], _, _ => Or.inl rfl
  | x :: rest, best, bestS => by
      unfold chooseBestAux
      dsimp only
      split
      · rcases chooseBestAux_mem score rest x (score x) with h | h
        · exact Or.inr (by rw [h]; exact List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases chooseBestAux_mem score rest best bestS with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

omit [Field F] [DecidableEq F] in
private theorem chooseBestFrom_mem {α : Type} (score : α → Nat) {xs : List α} {e : α}
    (h : chooseBestFrom score xs = some e) : e ∈ xs := by
  cases xs with
  | nil => simp [chooseBestFrom] at h
  | cons x rest =>
    simp only [chooseBestFrom, Option.some.injEq] at h
    subst h
    rcases chooseBestAux_mem score rest x (score x) with heq | hmem
    · rw [heq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ hmem

private theorem chooseNextStep_mem
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {isBoolAff : (List (Var × F) × F) → Bool}
    {P b P' : List (Var × F) × F} {localVis : Std.HashSet UInt64}
    (h : chooseNextStep edgeMap isBoolAff P localVis = some (b, P')) :
    (P, b) ∈ edgeMap.getD (affineHash P) [] ∧ P' = addAff P b := by
  unfold chooseNextStep at h
  dsimp only at h
  obtain ⟨e, hemem, hres⟩ := List.mem_filterMap.mp (chooseBestFrom_mem _ h)
  by_cases heq1 : decide (e.1 = P) = true
  · have he1 : e.1 = P := of_decide_eq_true heq1
    simp only [heq1, ↓reduceIte] at hres
    split at hres
    · cases hres
    · simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have heq : e = (P, e.2) := Prod.ext he1 rfl
      exact ⟨heq ▸ hemem, rfl⟩
  · simp only [heq1, Bool.false_eq_true, ↓reduceIte] at hres
    cases hres

private theorem walkChain_sound {w : Var → F}
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {isBoolAff : (List (Var × F) × F) → Bool}
    (hedge : EdgeMapSound w edgeMap) :
    ∀ (fuel : Nat) (P : List (Var × F) × F) (xs : List (List (Var × F) × F))
      (localVis : Std.HashSet UInt64) (hs : List UInt64),
      PairwiseOrtho w xs →
      affineDenote w P = (xs.map (affineDenote w)).sum →
      let res := walkChain edgeMap isBoolAff fuel P xs localVis hs
      PairwiseOrtho w res.1 ∧ affineDenote w res.2.1 = (res.1.map (affineDenote w)).sum
  | 0, _, _, _, _, ho, hsum => ⟨ho, hsum⟩
  | fuel + 1, P, xs, localVis, hs, ho, hsum => by
      unfold walkChain
      cases hch : chooseNextStep edgeMap isBoolAff P localVis with
      | none => exact ⟨ho, hsum⟩
      | some pair =>
        rcases pair with ⟨b, P'⟩
        obtain ⟨hmem, rfl⟩ := chooseNextStep_mem hch
        have hor := hedge (affineHash P) (P, b) hmem
        have hstep := pairwiseOrtho_cons ho hsum hor
        exact walkChain_sound hedge fuel (addAff P b) (b :: xs) _ _ hstep.1 hstep.2

private theorem collectChainStarts_sound {w : Var → F}
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {isBoolAff : (List (Var × F) × F) → Bool}
    (hedge : EdgeMapSound w edgeMap) :
    ∀ (cands : List ((List (Var × F) × F) × (List (Var × F) × F)))
      (budget : Nat) (gVis : Std.HashSet UInt64)
      (acc : List (List (List (Var × F) × F) × (List (Var × F) × F))),
      (∀ e ∈ cands, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) →
      (∀ ch ∈ acc, PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum) →
      ∀ ch ∈ collectChainStarts edgeMap isBoolAff cands budget gVis acc,
        PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum
  | [], _, _, _, _, hacc => hacc
  | _ :: _, 0, _, _, _, hacc => hacc
  | (P0, b0) :: rest, budget + 1, gVis, acc, hcands, hacc => by
      unfold collectChainStarts
      dsimp only
      have hrest : ∀ e ∈ rest, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0 :=
        fun e he => hcands e (List.mem_cons_of_mem _ he)
      split
      · exact collectChainStarts_sound hedge rest (budget + 1) gVis acc hrest hacc
      · split
        · have hor0 := hcands (P0, b0) (List.mem_cons_self ..)
          have hbase : PairwiseOrtho w [b0, P0] := by
            simpa [PairwiseOrtho] using hor0.symm
          have hsum0 : affineDenote w (addAff P0 b0) = ([b0, P0].map (affineDenote w)).sum := by
            rw [addAff_denote]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            ring
          have hwalk := walkChain_sound (isBoolAff := isBoolAff) hedge 256 (addAff P0 b0) [b0, P0]
            ((({} : Std.HashSet UInt64).insert (affineHash P0)).insert (affineHash (addAff P0 b0)))
            [affineHash (addAff P0 b0), affineHash (negAff (addAff P0 b0))] hbase hsum0
          apply collectChainStarts_sound hedge rest budget _ _ hrest
          intro ch hch
          rcases List.mem_cons.mp hch with rfl | hch'
          · exact hwalk
          · exact hacc ch hch'
        · exact collectChainStarts_sound hedge rest (budget + 1) gVis acc hrest hacc

private theorem collectPrefixChains_sound {w : Var → F}
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {isBoolAff : (List (Var × F) × F) → Bool}
    {edges : List ((List (Var × F) × F) × (List (Var × F) × F))}
    (hedge : EdgeMapSound w edgeMap)
    (hedges : ∀ e ∈ edges, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) :
    ∀ ch ∈ collectPrefixChains edgeMap isBoolAff edges,
      PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum := by
  unfold collectPrefixChains
  apply collectChainStarts_sound hedge
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hedges e (List.mem_filter.mp h1).1
    · exact hedges e h2
  · intro _ h; cases h

private theorem insertBoolFromAff_sound {w : Var → F}
    {boolSet : Std.HashSet Var} {x : List (Var × F) × F}
    (hb : BoolSound w boolSet) (hx01 : affineDenote w x = 0 ∨ affineDenote w x = 1) :
    BoolSound w (insertBoolFromAff boolSet x).1 := by
  unfold insertBoolFromAff
  cases hx1 : x.1 with
  | nil => exact hb
  | cons hd tl =>
    rcases hd with ⟨v, k⟩
    cases tl with
    | cons _ _ => exact hb
    | nil =>
      dsimp only
      split
      · rename_i hc
        split
        · exact hb
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          apply boolSound_insert hb
          unfold affineDenote at hx01
          rw [hx1] at hx01
          rcases hc with ⟨rfl, hx2⟩ | ⟨rfl, hx2⟩
          · rw [hx2] at hx01
            simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul] using hx01
          · rw [hx2] at hx01
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_one_mul] at hx01
            rcases hx01 with h0 | h1
            · right; linear_combination -h0
            · left; linear_combination -h1
      · exact hb

private theorem applyBoolAffList_sound {w : Var → F} :
    ∀ (xs : List (List (Var × F) × F)) (boolSet : Std.HashSet Var)
      (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
      (dbl : List (List (Var × F) × F)) (changed : Bool),
      BoolSound w boolSet → DirectBoolSound w db →
      (∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) →
      (∀ x ∈ xs, affineDenote w x = 0 ∨ affineDenote w x = 1) →
      let res := applyBoolAffList boolSet db dbl changed xs
      BoolSound w res.1 ∧ DirectBoolSound w res.2.1 ∧
        ∀ a ∈ res.2.2.1, affineDenote w a = 0 ∨ affineDenote w a = 1
  | [], _, _, _, _, hb, hdb, hdbl, _ => ⟨hb, hdb, hdbl⟩
  | x :: rest, boolSet, db, dbl, changed, hb, hdb, hdbl, hxs => by
      unfold applyBoolAffList
      have hx01 := hxs x (List.mem_cons_self ..)
      have hdb' := insertDirectBoolPair_sound hdb hdbl hx01
      have hbs' := insertBoolFromAff_sound hb hx01
      have hrest : ∀ y ∈ rest, affineDenote w y = 0 ∨ affineDenote w y = 1 :=
        fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      exact applyBoolAffList_sound rest _ _ _ _ hbs' hdb'.1 hdb'.2 hrest

private theorem applyPrefixBoolChains_sound {w : Var → F} :
    ∀ (chains : List (List (List (Var × F) × F) × (List (Var × F) × F)))
      (boolSet : Std.HashSet Var)
      (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
      (dbl : List (List (Var × F) × F)) (changed : Bool),
      BoolSound w boolSet → DirectBoolSound w db →
      (∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) →
      (∀ ch ∈ chains, PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum) →
      let res := applyPrefixBoolChains chains boolSet db dbl changed
      BoolSound w res.1 ∧ DirectBoolSound w res.2.1 ∧
        ∀ a ∈ res.2.2.1, affineDenote w a = 0 ∨ affineDenote w a = 1
  | [], _, _, _, _, hb, hdb, hdbl, _ => ⟨hb, hdb, hdbl⟩
  | (xs, Pend) :: rest, boolSet, db, dbl, changed, hb, hdb, hdbl, hch => by
      unfold applyPrefixBoolChains
      have hcur := hch (xs, Pend) (List.mem_cons_self ..)
      have hrest : ∀ ch ∈ rest,
          PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum :=
        fun ch hc => hch ch (List.mem_cons_of_mem _ hc)
      by_cases h1 : isKnownBoolAff boolSet db Pend = true
      · rw [if_pos h1]
        have hP01 := isKnownBoolAff_sound hb hdb h1
        have hxs : ∀ x ∈ xs, affineDenote w x = 0 ∨ affineDenote w x = 1 := by
          intro x hx
          rcases pairwiseOrtho_mem_eq_zero_or_sum hcur.1 hcur.2 hx with h0 | heq
          · exact Or.inl h0
          · rw [heq]; exact hP01
        have hr := applyBoolAffList_sound xs boolSet db dbl changed hb hdb hdbl hxs
        exact applyPrefixBoolChains_sound rest _ _ _ _ hr.1 hr.2.1 hr.2.2 hrest
      · rw [if_neg h1]
        by_cases h2 : isKnownBoolAff boolSet db (negAff Pend) = true
        · rw [if_pos h2]
          have hP01 := isKnownBoolAff_sound hb hdb h2
          have hno := pairwiseOrtho_map_negAff hcur.1
          have hnsum : affineDenote w (negAff Pend) = ((xs.map negAff).map (affineDenote w)).sum := by
            rw [negAff_denote, map_negAff_sum, hcur.2]
          have hxs : ∀ x ∈ xs.map negAff, affineDenote w x = 0 ∨ affineDenote w x = 1 := by
            intro x hx
            rcases pairwiseOrtho_mem_eq_zero_or_sum hno hnsum hx with h0 | heq
            · exact Or.inl h0
            · rw [heq]; exact hP01
          have hr := applyBoolAffList_sound (xs.map negAff) boolSet db dbl changed hb hdb hdbl hxs
          exact applyPrefixBoolChains_sound rest _ _ _ _ hr.1 hr.2.1 hr.2.2 hrest
        · rw [if_neg h2]
          exact applyPrefixBoolChains_sound rest boolSet db dbl changed hb hdb hdbl hrest

private theorem refineBoolWithPrefixChains_sound {w : Var → F}
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {edges : List ((List (Var × F) × F) × (List (Var × F) × F))}
    (hedge : EdgeMapSound w edgeMap)
    (hedges : ∀ e ∈ edges, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) :
    ∀ (fuel : Nat) (pre : PreResult F),
      PreResultSound w pre →
      PreResultSound w (refineBoolWithPrefixChains edgeMap edges fuel pre)
  | 0, _, hpre => hpre
  | fuel + 1, pre, hpre => by
      unfold refineBoolWithPrefixChains
      dsimp only
      have hchains := collectPrefixChains_sound (isBoolAff := isKnownBoolAff (PreResult.boolSet pre) (PreResult.directBool pre))
        hedge hedges
      have hr := applyPrefixBoolChains_sound _ (PreResult.boolSet pre) (PreResult.directBool pre) (PreResult.directList pre) false
        hpre.bool hpre.direct hpre.directList hchains
      split
      · have hcas := runCascades_sound (min (PreResult.cascades pre).length 128) _ _ _ (PreResult.cascades pre)
          hr.1 hr.2.1 hr.2.2 hpre.casc
        exact refineBoolWithPrefixChains_sound hedge hedges fuel _
          { bool := hcas.1, direct := hcas.2.1, directList := hcas.2.2.1,
            casc := hcas.2.2.2, linOk := hpre.linOk, mulOk := hpre.mulOk }
      · exact { hpre with bool := hr.1, direct := hr.2.1, directList := hr.2.2 }

private theorem recordDirectBool_sound {w : Var → F} {f : Facts F}
    {affA affB : List (Var × F) × F} (hf : FactsSound w f)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    FactsSound w (recordDirectBool f affA affB) := by
  unfold recordDirectBool
  cases ho : recordDirectBoolOpt affA affB with
  | none => exact hf
  | some a => exact hf.addDirectBool_sound (recordDirectBoolOpt_sound ho hprod)

private theorem recordLinearFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {aff : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) (hzero : affineDenote w aff = 0) :
    FactsSound w (recordLinearFacts boolSet f aff) := by
  unfold recordLinearFacts
  cases huni : uniformOf aff with
  | some pair =>
    rcases pair with ⟨vs, r⟩
    simp only [huni]
    split
    · rename_i hall
      have hbits : ∀ v ∈ vs, w v = 0 ∨ w v = 1 :=
        fun v hv => hb v ((List.all_eq_true.mp hall) v hv)
      obtain ⟨hnd, hsumEq⟩ := uniformOf_sound huni
      have hsum : (vs.map w).sum = r := hsumEq w hzero
      let f1 := if noRootFrom 1 vs.length r then f.addForcedVars vs else f
      have hf1 : FactsSound w f1 := by
        dsimp only [f1]; split
        · rename_i hno1
          apply hf.addForcedVars_sound
          intro v hv
          rcases hbits v hv with h0 | h1
          · exact h0
          · exact False.elim (sum_ne_of_one_mem hnd hbits hno1 hv h1 hsum)
        · exact hf
      change FactsSound w (if noRootFrom 2 (vs.length - 1) r then f1.addClique vs else f1)
      split
      · rename_i hno2
        apply hf1.addClique_sound
        intro x hx y hy hne ⟨hx1, hy1⟩
        exact sum_ne_of_two_mem hnd hbits hno2 hx hy hne hx1 hy1 hsum
      · exact hf1
    · exact hf
  | none =>
    simp only [huni]
    cases hsemi : semiUniformOf aff with
    | none =>
      simp only [hsemi]
      split
      · have hca0 : affineDenote w (canonAff aff) = 0 := (canonAff_zero_iff w aff).mpr hzero
        have hnca0 : affineDenote w (negAff (canonAff aff)) = 0 := by
          rw [negAff_denote, hca0, neg_zero]
        exact (hf.addDirectBool_sound (Or.inl hca0)).addDirectBool_sound (Or.inl hnca0)
      · exact hf
    | some triple =>
      rcases triple with ⟨p, C, r⟩
      simp only [hsemi]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
        obtain ⟨⟨rfl, hbp⟩, hbc⟩ := hcond
        have hwp : w p = 0 ∨ w p = 1 := hb p hbp
        have hbitsC : ∀ v ∈ C, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbc v hv)
        obtain ⟨hndC, hdiff⟩ := semiUniformOf_sound hsemi
        have hsumEq : (C.map w).sum = w p := (sub_eq_zero.mp (hdiff w hzero)).symm
        let f1 := if noRootFrom 1 C.length (0 : F) then f.addImpls C p else f
        have hf1 : FactsSound w f1 := by
          dsimp only [f1]
          split
          · rename_i hno1
            apply hf.addImpls_sound
            intro c hc hc1
            rcases hwp with hp0 | hp1
            · rw [hp0] at hsumEq
              exact False.elim (sum_ne_of_one_mem hndC hbitsC hno1 hc hc1 hsumEq)
            · exact hp1
          · exact hf
        let f2 := match C with | [q] => f1.addImpls [p] q | _ => f1
        have hf2 : FactsSound w f2 := by
          dsimp only [f2]
          cases hC : C with
          | nil => exact hf1
          | cons q rest =>
            cases rest with
            | cons _ _ => exact hf1
            | nil =>
              apply hf1.addImpls_sound
              intro c hc hc1
              simp only [List.mem_singleton] at hc; subst hc
              simp only [hC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero] at hsumEq
              exact hsumEq.trans hc1
        change FactsSound w (if C.length ≥ 2 && noRootFrom 2 (C.length - 1) (0 : F) &&
            noRootFrom 2 (C.length - 1) (1 : F) then f2.addClique C else f2)
        split
        · rename_i hclq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hclq
          obtain ⟨⟨_, hno0⟩, hno1⟩ := hclq
          apply hf2.addClique_sound
          intro x hx y hy hne ⟨hx1, hy1⟩
          rcases hwp with hp0 | hp1
          · rw [hp0] at hsumEq
            exact sum_ne_of_two_mem hndC hbitsC hno0 hx hy hne hx1 hy1 hsumEq
          · rw [hp1] at hsumEq
            exact sum_ne_of_two_mem hndC hbitsC hno1 hx hy hne hx1 hy1 hsumEq
        · exact hf2
      · exact hf

private theorem recordUniformProdFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {affA affB : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    FactsSound w (recordUniformProdFacts boolSet f affA affB) := by
  unfold recordUniformProdFacts
  cases huniA : uniformOf affA with
  | none => simp [huniA]; exact hf
  | some pairA =>
    cases huniB : uniformOf affB with
    | none => simp [huniA, huniB]; exact hf
    | some pairB =>
      rcases pairA with ⟨A, ra⟩
      rcases pairB with ⟨B, rb⟩
      simp only [huniA, huniB]
      by_cases hall : (A.all boolSet.contains && B.all boolSet.contains) = true
      · rw [if_pos hall]
        simp only [Bool.and_eq_true, List.all_eq_true] at hall
        have hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1 := fun v hv => hb v (hall.1 v hv)
        have hbitsB : ∀ v ∈ B, w v = 0 ∨ w v = 1 := fun v hv => hb v (hall.2 v hv)
        obtain ⟨hndA, hsumA⟩ := uniformOf_sound huniA
        obtain ⟨hndB, hsumB⟩ := uniformOf_sound huniB
        have hor : (A.map w).sum = ra ∨ (B.map w).sum = rb := by
          rcases mul_eq_zero.mp hprod with hl | hr
          · exact Or.inl (hsumA w hl)
          · exact Or.inr (hsumB w hr)
        let f1 :=
          if A == B && noRootFrom 1 A.length ra && noRootFrom 1 A.length rb then
            f.addForcedVars A
          else f
        have hf1 : FactsSound w f1 := by
          dsimp only [f1]; split
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨rfl, hnoA⟩, hnoB⟩ := hc
            apply hf.addForcedVars_sound
            intro v hv
            rcases hbitsA v hv with h0 | h1
            · exact h0
            · rcases hor with hA | hB
              · exact False.elim (sum_ne_of_one_mem hndA hbitsA hnoA hv h1 hA)
              · exact False.elim (sum_ne_of_one_mem hndA hbitsA hnoB hv h1 hB)
          · exact hf
        let f2 :=
          if noRootFrom 1 A.length ra && noRootFrom 1 B.length rb then
            f1.addForcedVars (intersectSorted A B)
          else f1
        have hf2 : FactsSound w f2 := by
          dsimp only [f2]; split
          · rename_i hc; simp only [Bool.and_eq_true] at hc
            apply hf1.addForcedVars_sound
            intro v hv
            obtain ⟨hvA, hvB⟩ := intersectSorted_mem hv
            rcases hbitsA v hvA with h0 | h1
            · exact h0
            · rcases hor with hA | hB
              · exact False.elim (sum_ne_of_one_mem hndA hbitsA hc.1 hvA h1 hA)
              · exact False.elim (sum_ne_of_one_mem hndB hbitsB hc.2 hvB h1 hB)
          · exact hf1
        let f3 :=
          if A == B && noRootFrom 2 (A.length - 1) ra && noRootFrom 2 (A.length - 1) rb then
            f2.addClique A
          else f2
        have hf3 : FactsSound w f3 := by
          dsimp only [f3]; split
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨rfl, hnoA⟩, hnoB⟩ := hc
            apply hf2.addClique_sound
            intro x hx y hy hne ⟨hx1, hy1⟩
            rcases hor with hA | hB
            · exact sum_ne_of_two_mem hndA hbitsA hnoA hx hy hne hx1 hy1 hA
            · exact sum_ne_of_two_mem hndA hbitsA hnoB hx hy hne hx1 hy1 hB
          · exact hf2
        let f4 := match B with
          | [b] => if noRootFrom 1 A.length ra && rb == 1 then f3.addImpls A b else f3
          | _ => f3
        have hf4 : FactsSound w f4 := by
          dsimp only [f4]
          cases hB : B with
          | nil => simp [hB]; exact hf3
          | cons b brest =>
            cases brest with
            | cons _ _ => simp [hB]; exact hf3
            | nil =>
              simp only [hB]
              split
              · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
                apply hf3.addImpls_sound
                intro a ha ha1
                rcases hor with hA | hBeq
                · exact False.elim (sum_ne_of_one_mem hndA hbitsA hc.1 ha ha1 hA)
                · simp only [hB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                    add_zero, hc.2] at hBeq
                  exact hBeq
              · exact hf3
        let f5 := match A with
          | [a] => if noRootFrom 1 B.length rb && ra == 1 then f4.addImpls B a else f4
          | _ => f4
        have hf5 : FactsSound w f5 := by
          dsimp only [f5]
          cases hA : A with
          | nil => simp [hA]; exact hf4
          | cons a arest =>
            cases arest with
            | cons _ _ => simp [hA]; exact hf4
            | nil =>
              simp only [hA]
              split
              · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
                apply hf4.addImpls_sound
                intro b hb hb1
                rcases hor with hAeq | hB
                · simp only [hA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                    add_zero, hc.2] at hAeq
                  exact hAeq
                · exact False.elim (sum_ne_of_one_mem hndB hbitsB hc.1 hb hb1 hB)
              · exact hf4
        change FactsSound w (if A.length * B.length ≤ 4096 || A.length == 1 || B.length == 1 then
          let f6 := if noRootFrom 1 A.length ra && noRootFrom 1 B.length rb then f5.addExclPairs A B else f5
          let f7 := if noRootFrom 1 A.length ra && noRootFrom 2 (B.length - 1) rb && isSubsetSorted A B then
            f6.addExclPairs A B else f6
          if noRootFrom 1 B.length rb && noRootFrom 2 (A.length - 1) ra && isSubsetSorted B A then
            f7.addExclPairs B A else f7
          else f5)
        by_cases hsz : (A.length * B.length ≤ 4096 || A.length == 1 || B.length == 1) = true
        · rw [if_pos hsz]
          let f6 :=
            if noRootFrom 1 A.length ra && noRootFrom 1 B.length rb then
              f5.addExclPairs A B
            else f5
          have hf6 : FactsSound w f6 := by
            dsimp only [f6]; split
            · rename_i hc; simp only [Bool.and_eq_true] at hc
              apply hf5.addExclPairs_sound
              intro x hx y hy _ ⟨hx1, hy1⟩
              rcases hor with hA | hB
              · exact sum_ne_of_one_mem hndA hbitsA hc.1 hx hx1 hA
              · exact sum_ne_of_one_mem hndB hbitsB hc.2 hy hy1 hB
            · exact hf5
          let f7 :=
            if noRootFrom 1 A.length ra && noRootFrom 2 (B.length - 1) rb && isSubsetSorted A B then
              f6.addExclPairs A B
            else f6
          have hf7 : FactsSound w f7 := by
            dsimp only [f7]; split
            · rename_i hc; simp only [Bool.and_eq_true] at hc
              obtain ⟨⟨hnoA, hnoB⟩, hsub⟩ := hc
              apply hf6.addExclPairs_sound
              intro x hx y hy hne ⟨hx1, hy1⟩
              rcases hor with hA | hB
              · exact sum_ne_of_one_mem hndA hbitsA hnoA hx hx1 hA
              · exact sum_ne_of_two_mem hndB hbitsB hnoB (isSubsetSorted_sound hsub x hx) hy hne hx1 hy1 hB
            · exact hf6
          change FactsSound w (if noRootFrom 1 B.length rb && noRootFrom 2 (A.length - 1) ra &&
              isSubsetSorted B A then f7.addExclPairs B A else f7)
          split
          · rename_i hc; simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨hnoB, hnoA⟩, hsub⟩ := hc
            apply hf7.addExclPairs_sound
            intro x hx y hy hne ⟨hx1, hy1⟩
            rcases hor with hA | hB
            · exact sum_ne_of_two_mem hndA hbitsA hnoA (isSubsetSorted_sound hsub x hx) hy hne hx1 hy1 hA
            · exact sum_ne_of_one_mem hndB hbitsB hnoB hx hx1 hB
          · exact hf7
        · rw [if_neg hsz]; exact hf5
      · rw [if_neg hall]; exact hf

private theorem recordSemiUniPair_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {p : Var} {C B : List Var} {rc rb : F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hndC : C.Nodup) (hndB : B.Nodup)
    (hor : w p - (C.map w).sum = rc ∨ (B.map w).sum = rb) :
    FactsSound w (recordSemiUniPair boolSet f p C rc B rb) := by
  unfold recordSemiUniPair
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hbp⟩, hbc⟩, hbb⟩ := hc
    have hwp : w p = 0 ∨ w p = 1 := hb p hbp
    have hbitsC : ∀ v ∈ C, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbc v hv)
    have hbitsB : ∀ v ∈ B, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbb v hv)
    let f1 :=
      if noRootFrom 1 C.length (0 : F) && noRootFrom 1 B.length (0 : F) then
        f.addImpls (intersectSorted C B) p
      else f
    have hf1 : FactsSound w f1 := by
      dsimp only [f1]; split
      · rename_i hno; simp only [Bool.and_eq_true] at hno
        apply hf.addImpls_sound
        intro v hv hv1
        obtain ⟨hvC, hvB⟩ := intersectSorted_mem hv
        rcases hwp with hp0 | hp1
        · rcases hor with hC | hB
          · rw [hp0, zero_sub, neg_eq_zero] at hC
            exact False.elim (sum_ne_of_one_mem hndC hbitsC hno.1 hvC hv1 hC)
          · exact False.elim (sum_ne_of_one_mem hndB hbitsB hno.2 hvB hv1 hB)
        · exact hp1
      · exact hf
    change FactsSound w (if C == B && C.length ≥ 2 &&
        noRootFrom 2 (C.length - 1) (0 : F) && noRootFrom 2 (C.length - 1) (1 : F) then
      f1.addClique C else f1)
    split
    · rename_i hclq; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hclq
      obtain ⟨⟨⟨rfl, _⟩, hno0⟩, hno1⟩ := hclq
      apply hf1.addClique_sound
      intro x hx y hy hne ⟨hx1, hy1⟩
      rcases hor with hC | hB
      · have hsum : (C.map w).sum = w p := (sub_eq_zero.mp hC).symm
        rcases hwp with hp0 | hp1
        · rw [hp0] at hsum; exact sum_ne_of_two_mem hndC hbitsC hno0 hx hy hne hx1 hy1 hsum
        · rw [hp1] at hsum; exact sum_ne_of_two_mem hndC hbitsC hno1 hx hy hne hx1 hy1 hsum
      · exact sum_ne_of_two_mem hndC hbitsC hno0 hx hy hne hx1 hy1 hB
    · exact hf1
  · exact hf

private theorem recordSemiUniformProdFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {affA affB : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    FactsSound w (recordSemiUniformProdFacts boolSet f affA affB) := by
  unfold recordSemiUniformProdFacts
  cases hsA : semiUniformOf affA with
  | some tA =>
    rcases tA with ⟨pa, A, ra⟩
    cases hsB : semiUniformOf affB with
    | some tB =>
      rcases tB with ⟨pb, B, rb⟩
      simp only [hsA, hsB]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
        obtain ⟨⟨⟨rfl, rfl⟩, hbpa⟩, hbA⟩ := hcond
        have hwpa : w pa = 0 ∨ w pa = 1 := hb pa hbpa
        have hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbA v hv)
        obtain ⟨hndA, hdiffA⟩ := semiUniformOf_sound hsA
        obtain ⟨_, hdiffB⟩ := semiUniformOf_sound hsB
        have hor : w pa - (A.map w).sum = ra ∨ w pa - (A.map w).sum = rb := by
          rcases mul_eq_zero.mp hprod with hl | hr
          · exact Or.inl (hdiffA w hl)
          · exact Or.inr (hdiffB w hr)
        split
        · rename_i hr01
          have hor01 : w pa - (A.map w).sum = 0 ∨ w pa - (A.map w).sum = 1 := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr01
            rcases hr01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hor
            · exact hor.symm
          let f1 :=
            if noRootFrom 1 A.length (0 : F) && noRootFrom 1 A.length (-1 : F) then
              f.addImpls A pa
            else f
          have hf1 : FactsSound w f1 := by
            dsimp only [f1]; split
            · rename_i hno; simp only [Bool.and_eq_true] at hno
              apply hf.addImpls_sound
              intro c hc hc1
              rcases hwpa with hp0 | hp1
              · rcases hor01 with h0 | h1
                · rw [hp0, zero_sub, neg_eq_zero] at h0
                  exact False.elim (sum_ne_of_one_mem hndA hbitsA hno.1 hc hc1 h0)
                · have hneg : (A.map w).sum = -1 := by linear_combination hp0 - h1
                  exact False.elim (sum_ne_of_one_mem hndA hbitsA hno.2 hc hc1 hneg)
              · exact hp1
            · exact hf
          change FactsSound w (if A.length ≥ 2 && noRootFrom 2 (A.length - 1) (0 : F) &&
              noRootFrom 2 (A.length - 1) (1 : F) && noRootFrom 2 (A.length - 1) (-1 : F) then
            f1.addClique A else f1)
          split
          · rename_i hclq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hclq
            obtain ⟨⟨⟨_, hno0⟩, hno1⟩, hnom1⟩ := hclq
            apply hf1.addClique_sound
            intro x hx y hy hne ⟨hx1, hy1⟩
            rcases hwpa with hp0 | hp1
            · rcases hor01 with h0 | h1
              · rw [hp0, zero_sub, neg_eq_zero] at h0
                exact sum_ne_of_two_mem hndA hbitsA hno0 hx hy hne hx1 hy1 h0
              · have hneg : (A.map w).sum = -1 := by linear_combination hp0 - h1
                exact sum_ne_of_two_mem hndA hbitsA hnom1 hx hy hne hx1 hy1 hneg
            · rcases hor01 with h0 | h1
              · have h1' : (A.map w).sum = 1 := by linear_combination hp1 - h0
                exact sum_ne_of_two_mem hndA hbitsA hno1 hx hy hne hx1 hy1 h1'
              · have h0' : (A.map w).sum = 0 := by linear_combination hp1 - h1
                exact sum_ne_of_two_mem hndA hbitsA hno0 hx hy hne hx1 hy1 h0'
          · exact hf1
        · split
          · rename_i hrm1
            have horm1 : w pa - (A.map w).sum = 0 ∨ w pa - (A.map w).sum = -1 := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrm1
              rcases hrm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hor
              · exact hor.symm
            cases hA : A with
            | nil => simp [hA]; exact hf
            | cons q arest =>
              cases arest with
              | cons _ _ => simp [hA]; exact hf
              | nil =>
                simp only [hA]
                split
                · rename_i hno
                  apply hf.addImpls_sound
                  intro c hc hc1
                  simp only [List.mem_singleton] at hc; subst hc
                  have hwq : w q = 0 ∨ w q = 1 := hbitsA q (by simp [hA])
                  rcases hwq with hq0 | hq1
                  · simp only [hA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      add_zero, hc1, hq0, sub_zero] at horm1
                    rcases horm1 with h10 | h1m1
                    · exact False.elim (one_ne_zero h10)
                    · have hne := noRootFrom_spec hno (Nat.le_refl 1) (by omega)
                      simp only [Nat.cast_one] at hne
                      exact False.elim (hne h1m1)
                  · exact hq1
                · exact hf
          · exact hf
      · exact hf
    | none =>
      simp only [hsA, hsB]
      cases huniB : uniformOf affB with
      | none => simp [huniB]; exact hf
      | some pB =>
        rcases pB with ⟨B, rb⟩
        simp only [huniB]
        obtain ⟨hndA, hdiffA⟩ := semiUniformOf_sound hsA
        obtain ⟨hndB, hsumB⟩ := uniformOf_sound huniB
        have hor : w pa - (A.map w).sum = ra ∨ (B.map w).sum = rb := by
          rcases mul_eq_zero.mp hprod with hl | hr
          · exact Or.inl (hdiffA w hl)
          · exact Or.inr (hsumB w hr)
        exact recordSemiUniPair_sound hb hf hndA hndB hor
  | none =>
    cases hsB : semiUniformOf affB with
    | none => simp [hsA, hsB]; exact hf
    | some tB =>
      rcases tB with ⟨pb, B, rb⟩
      simp only [hsA, hsB]
      cases huniA : uniformOf affA with
      | none => simp [huniA]; exact hf
      | some pA =>
        rcases pA with ⟨A, ra⟩
        simp only [huniA]
        obtain ⟨hndB, hdiffB⟩ := semiUniformOf_sound hsB
        obtain ⟨hndA, hsumA⟩ := uniformOf_sound huniA
        have hor : w pb - (B.map w).sum = rb ∨ (A.map w).sum = ra := by
          rcases mul_eq_zero.mp hprod with hl | hr
          · exact Or.inr (hsumA w hl)
          · exact Or.inl (hdiffB w hr)
        exact recordSemiUniPair_sound hb hf hndB hndA hor

private theorem recordNonMul_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {e : ArithExpr F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) (he : e.denote w = 0) :
    FactsSound w (recordNonMul boolSet f e) := by
  unfold recordNonMul
  cases haff : affineOf e with
  | none => simp [haff]; exact hf
  | some aff => simp only [haff]; exact recordLinearFacts_sound hb hf ((affineOf_denote w haff).symm.trans he)

theorem recordConstraintFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {c : ArithExpr F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) (hc : c.denote w = 0) :
    FactsSound w (recordConstraintFacts boolSet f c) := by
  have hc' : (peelScale c).denote w = 0 := peelScale_of_zero w c hc
  unfold recordConstraintFacts
  dsimp only
  cases hpeel : peelScale c with
  | mul lhs rhs =>
    simp only [hpeel]
    rw [hpeel] at hc'
    simp only [Scalar.Circuit.ArithExpr.denote] at hc'
    cases haffA : affineOf lhs with
    | none => simp [haffA]; exact hf
    | some affA =>
      cases haffB : affineOf rhs with
      | none => simp [haffA, haffB]; exact hf
      | some affB =>
        simp only [haffA, haffB]
        have hprod : affineDenote w affA * affineDenote w affB = 0 := by
          rw [← affineOf_denote w haffA, ← affineOf_denote w haffB]; exact hc'
        split
        · rename_i heA
          split
          · rename_i hneA
            have hA0 : affA.1 = [] := List.isEmpty_iff.mp heA
            have hne : affA.2 ≠ 0 := bne_iff_ne.mp hneA
            have hAeq : affineDenote w affA = affA.2 := by simp [affineDenote, hA0]
            rw [hAeq] at hprod
            exact recordLinearFacts_sound hb hf ((mul_eq_zero.mp hprod).resolve_left hne)
          · exact hf
        · split
          · rename_i heB
            split
            · rename_i hneB
              have hB0 : affB.1 = [] := List.isEmpty_iff.mp heB
              have hne : affB.2 ≠ 0 := bne_iff_ne.mp hneB
              have hBeq : affineDenote w affB = affB.2 := by simp [affineDenote, hB0]
              rw [hBeq] at hprod
              exact recordLinearFacts_sound hb hf ((mul_eq_zero.mp hprod).resolve_right hne)
            · exact hf
          · have hf1 := recordDirectBool_sound hf hprod
            have hf2 := recordUniformProdFacts_sound hb hf1 hprod
            exact recordSemiUniformProdFacts_sound hb hf2 hprod
  | const _ | var _ | add _ _ | sub _ _ =>
    simp only [hpeel]
    exact recordNonMul_sound hb hf (hpeel ▸ hc')

private theorem collectFactsFromPre_sound {boolSet : Std.HashSet Var}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))}
    {dbl : List (List (Var × F) × F)}
    {linAffs : List (List (Var × F) × F)}
    {mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))} {w : Var → F}
    (hb : BoolSound w boolSet) (hdb : DirectBoolSound w db)
    (hdbl : ∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1)
    (hlin : ∀ a ∈ linAffs, affineDenote w a = 0)
    (hmul : ∀ p ∈ mulAffs, affineDenote w p.1 * affineDenote w p.2 = 0) :
    FactsSound w (collectFactsFromPre boolSet db dbl linAffs mulAffs) := by
  unfold collectFactsFromPre
  have hfoldLin : ∀ (ls : List (List (Var × F) × F)) (acc : Facts F),
      FactsSound w acc → (∀ a ∈ ls, affineDenote w a = 0) →
      FactsSound w (ls.foldl (recordLinearFacts boolSet) acc) := by
    intro ls
    induction ls with
    | nil => intro acc hacc _; exact hacc
    | cons a rest ih =>
        intro acc hacc ha
        exact ih _ (recordLinearFacts_sound hb hacc (ha a (List.mem_cons_self ..)))
          (fun x hx => ha x (List.mem_cons_of_mem _ hx))
  have hfoldMul : ∀ (ms : List ((List (Var × F) × F) × (List (Var × F) × F))) (acc : Facts F),
      FactsSound w acc → (∀ p ∈ ms, affineDenote w p.1 * affineDenote w p.2 = 0) →
      FactsSound w (ms.foldl (fun f (affA, affB) =>
        let f' := recordUniformProdFacts boolSet f affA affB
        recordSemiUniformProdFacts boolSet f' affA affB) acc) := by
    intro ms
    induction ms with
    | nil => intro acc hacc _; exact hacc
    | cons p rest ih =>
        intro acc hacc hp
        rcases p with ⟨affA, affB⟩
        have hprod := hp (affA, affB) (List.mem_cons_self ..)
        have h1 := recordUniformProdFacts_sound hb hacc hprod
        have h2 := recordSemiUniformProdFacts_sound hb h1 hprod
        exact ih _ h2 (fun x hx => hp x (List.mem_cons_of_mem _ hx))
  exact hfoldMul mulAffs _ (hfoldLin linAffs _ (factsSound_ofDirectBool hdb hdbl) hlin) hmul

theorem collectFacts_sound {boolSet : Std.HashSet Var} {cs : List (ArithExpr F)} {w : Var → F}
    (hb : BoolSound w boolSet) (sat : Scalar.Circuit.Satisfies cs w) :
    FactsSound w (collectFacts boolSet cs) := by
  unfold collectFacts
  suffices ∀ (ds : List (ArithExpr F)) (acc : Facts F),
      FactsSound w acc → Scalar.Circuit.Satisfies ds w →
      FactsSound w (ds.foldl (recordConstraintFacts boolSet) acc) by
    exact this cs Facts.empty (factsSound_empty w) sat
  intro ds
  induction ds with
  | nil => intro acc hacc _; exact hacc
  | cons c rest ih =>
      intro acc hacc hsat
      exact ih _ (recordConstraintFacts_sound hb hacc (hsat c (List.mem_cons_self ..)))
        (fun d hd => hsat d (List.mem_cons_of_mem _ hd))

omit [Field F] [DecidableEq F] in
theorem fastNodupAux_sound : ∀ (vs : List Var) (seen : Std.HashSet Var),
    fastNodupAux seen vs = true → vs.Nodup ∧ ∀ v ∈ vs, seen.contains v = false
  | [], _, _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | v :: rest, seen, h => by
      unfold fastNodupAux at h
      cases hc : seen.contains v with
      | true => simp [hc] at h
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hnd, hseen⟩ := fastNodupAux_sound rest (seen.insert v) h
        have hv_notin : v ∉ rest := by
          intro hv
          have := hseen v hv
          simp [Std.HashSet.contains_insert] at this
        refine ⟨List.nodup_cons.mpr ⟨hv_notin, hnd⟩, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hc
        · have hiu := hseen u hu'
          rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at hiu
          exact hiu.2

omit [Field F] [DecidableEq F] in
theorem fastNodup_sound {vs : List Var} (h : fastNodup vs = true) : vs.Nodup :=
  (fastNodupAux_sound vs {} h).1

omit [DecidableEq F] in
theorem checkChain_sound {w : Var → F} {implSet : Std.HashSet (Var × Var)}
    (hi : ImplSound w implSet) :
    ∀ {x : Var} {path : List Var} {root : Option Var},
      checkChain implSet x path root = true → w x = 1 →
      ∀ r, root = some r → w r = 1
  | _, _, none, _, _, _, hr => by cases hr
  | x, [], some target, h, hx, r, hr => by
      simp only [Option.some.injEq] at hr; subst hr
      simp only [checkChain, beq_iff_eq] at h
      exact h ▸ hx
  | x, next :: rest, some target, h, hx, r, hr => by
      simp only [Option.some.injEq] at hr; subst hr
      simp only [checkChain, Bool.and_eq_true] at h
      exact checkChain_sound hi h.2 (hi x next h.1 hx) target rfl

omit [DecidableEq F] in
theorem pairExcl_sound {w : Var → F} {exclPairs : Std.HashSet (Var × Var)}
    {cliqueOf : Std.HashMap Var (List Nat)}
    (he : ExclSound w exclPairs) (hc : CliqueSound w cliqueOf)
    {x y : Var} (h : pairExcl exclPairs cliqueOf x y = true) :
    ¬ (w x = 1 ∧ w y = 1) := by
  unfold pairExcl at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at h
  rcases h with hpair | ⟨hne, cid, hx, cid', hy, hceq⟩
  · exact he x y hpair
  · rw [hceq] at hy
    exact hc x y cid hne hx hy

omit [DecidableEq F] in
theorem sum_bool_of_allPairsExclFlex {exclPairs : Std.HashSet (Var × Var)}
    {cliqueOf : Std.HashMap Var (List Nat)} {w : Var → F}
    (he : ExclSound w exclPairs) (hc : CliqueSound w cliqueOf) :
    ∀ {vs : List Var},
      (∀ v ∈ vs, w v = 0 ∨ w v = 1) →
      allPairsExclFlex exclPairs cliqueOf vs = true →
      (vs.map w).sum = 0 ∨ (vs.map w).sum = 1
  | [], _, _ => Or.inl rfl
  | x :: rest, hbits, hp => by
      simp only [allPairsExclFlex, Bool.and_eq_true, List.all_eq_true] at hp
      have hrest := sum_bool_of_allPairsExclFlex he hc
        (fun v hv => hbits v (List.mem_cons_of_mem _ hv)) hp.2
      simp only [List.map_cons, List.sum_cons]
      rcases hbits x (List.mem_cons_self ..) with hx0 | hx1
      · rw [hx0, zero_add]; exact hrest
      · have hzeros : ∀ v ∈ rest, w v = 0 := by
          intro v hv
          rcases hbits v (List.mem_cons_of_mem _ hv) with hv0 | hv1
          · exact hv0
          · exact False.elim (pairExcl_sound he hc (hp.1 v hv) ⟨hx1, hv1⟩)
        have hsum0 : (rest.map w).sum = 0 := by
          clear hx1 hp hrest hbits
          induction rest with
          | nil => rfl
          | cons y tl ih =>
              simp [hzeros y (List.mem_cons_self ..),
                ih (fun z hz => hzeros z (List.mem_cons_of_mem _ hz))]
        rw [hx1, hsum0, add_zero]
        exact Or.inr rfl

omit [DecidableEq F] in
private theorem exists_ne_zero_of_sum_ne_zero {w : Var → F} :
    ∀ {vs : List Var}, (vs.map w).sum ≠ 0 → ∃ v ∈ vs, w v ≠ 0
  | [], h => False.elim (h rfl)
  | x :: rest, h => by
      by_cases hx : w x = 0
      · simp only [List.map_cons, List.sum_cons, hx, zero_add] at h
        obtain ⟨v, hv, hne⟩ := exists_ne_zero_of_sum_ne_zero h
        exact ⟨v, List.mem_cons_of_mem _ hv, hne⟩
      · exact ⟨x, List.mem_cons_self .., hx⟩

omit [DecidableEq F] in
private theorem sum_bool_of_pairwiseExcl {w : Var → F} :
    ∀ {vs : List Var},
      vs.Nodup →
      (∀ v ∈ vs, w v = 0 ∨ w v = 1) →
      (∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) →
      (vs.map w).sum = 0 ∨ (vs.map w).sum = 1
  | [], _, _, _ => Or.inl rfl
  | x :: rest, hnd, hbits, hexcl => by
      have hnd' := List.nodup_cons.mp hnd
      have hrest := sum_bool_of_pairwiseExcl hnd'.2
        (fun v hv => hbits v (List.mem_cons_of_mem _ hv))
        (fun a ha b hb => hexcl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons, List.sum_cons]
      rcases hbits x (List.mem_cons_self ..) with hx0 | hx1
      · rw [hx0, zero_add]; exact hrest
      · have hzeros : ∀ v ∈ rest, w v = 0 := by
          intro v hv
          have hne : x ≠ v := fun heq => hnd'.1 (heq ▸ hv)
          rcases hbits v (List.mem_cons_of_mem _ hv) with hv0 | hv1
          · exact hv0
          · exact False.elim (hexcl x (List.mem_cons_self ..) v (List.mem_cons_of_mem _ hv) hne ⟨hx1, hv1⟩)
        have hsum0 : (rest.map w).sum = 0 := by
          clear hx1 hrest hbits hexcl hnd hnd'
          induction rest with
          | nil => rfl
          | cons y tl ih =>
              simp [hzeros y (List.mem_cons_self ..),
                ih (fun z hz => hzeros z (List.mem_cons_of_mem _ hz))]
        rw [hx1, hsum0, add_zero]
        exact Or.inr rfl

omit [DecidableEq F] in
private theorem all_zero_of_sum_zero_of_excl {w : Var → F} :
    ∀ {vs : List Var},
      vs.Nodup →
      (∀ v ∈ vs, w v = 0 ∨ w v = 1) →
      (∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) →
      (vs.map w).sum = 0 →
      ∀ v ∈ vs, w v = 0
  | [], _, _, _, _, _, hv => by cases hv
  | x :: rest, hnd, hbits, hexcl, hsum, v, hv => by
      have hnd' := List.nodup_cons.mp hnd
      rcases hbits x (List.mem_cons_self ..) with hx0 | hx1
      · simp only [List.map_cons, List.sum_cons, hx0, zero_add] at hsum
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hx0
        · exact all_zero_of_sum_zero_of_excl hnd'.2
            (fun u hu => hbits u (List.mem_cons_of_mem _ hu))
            (fun a ha b hb => hexcl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
            hsum v hv'
      · exfalso
        have hzeros : ∀ u ∈ rest, w u = 0 := by
          intro u hu
          have hne : x ≠ u := fun heq => hnd'.1 (heq ▸ hu)
          rcases hbits u (List.mem_cons_of_mem _ hu) with hu0 | hu1
          · exact hu0
          · exact False.elim (hexcl x (List.mem_cons_self ..) u (List.mem_cons_of_mem _ hu) hne ⟨hx1, hu1⟩)
        have hrest0 : (rest.map w).sum = 0 := by
          clear hx1 hsum hbits hexcl hnd hnd' hv
          induction rest with
          | nil => rfl
          | cons y tl ih =>
              simp [hzeros y (List.mem_cons_self ..),
                ih (fun z hz => hzeros z (List.mem_cons_of_mem _ hz))]
        simp only [List.map_cons, List.sum_cons, hx1, hrest0, add_zero] at hsum
        exact one_ne_zero hsum

omit [DecidableEq F] in
private theorem all_zero_of_sum_zero_of_allPairsExclFlex {exclPairs : Std.HashSet (Var × Var)}
    {cliqueOf : Std.HashMap Var (List Nat)} {w : Var → F}
    (he : ExclSound w exclPairs) (hc : CliqueSound w cliqueOf) :
    ∀ {vs : List Var},
      (∀ v ∈ vs, w v = 0 ∨ w v = 1) →
      allPairsExclFlex exclPairs cliqueOf vs = true →
      (vs.map w).sum = 0 →
      ∀ v ∈ vs, w v = 0
  | [], _, _, _, _, hv => by cases hv
  | x :: rest, hbits, hp, hsum, v, hv => by
      simp only [allPairsExclFlex, Bool.and_eq_true, List.all_eq_true] at hp
      rcases hbits x (List.mem_cons_self ..) with hx0 | hx1
      · simp only [List.map_cons, List.sum_cons, hx0, zero_add] at hsum
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hx0
        · exact all_zero_of_sum_zero_of_allPairsExclFlex he hc
            (fun u hu => hbits u (List.mem_cons_of_mem _ hu)) hp.2 hsum v hv'
      · exfalso
        have hzeros : ∀ u ∈ rest, w u = 0 := by
          intro u hu
          rcases hbits u (List.mem_cons_of_mem _ hu) with hu0 | hu1
          · exact hu0
          · exact False.elim (pairExcl_sound he hc (hp.1 u hu) ⟨hx1, hu1⟩)
        have hrest0 : (rest.map w).sum = 0 := by
          clear hx1 hsum hbits hp hv
          induction rest with
          | nil => rfl
          | cons y tl ih =>
              simp [hzeros y (List.mem_cons_self ..),
                ih (fun z hz => hzeros z (List.mem_cons_of_mem _ hz))]
        simp only [List.map_cons, List.sum_cons, hx1, hrest0, add_zero] at hsum
        exact one_ne_zero hsum

omit [DecidableEq F] in
mutual
  theorem checkRootProof_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) {root : RootCond} :
      ∀ {v : Var} {rp : RootProof},
        checkRootProof boolSet f root v rp = true → w v = 1 → root.holds w
    | _, .none, h, _ => by
        cases root with
        | none => trivial
        | var _ => simp [checkRootProof] at h
        | sum _ => simp [checkRootProof] at h
    | v, .chain path, h, hv => by
        cases root with
        | none => trivial
        | var r =>
          simp only [checkRootProof] at h
          exact checkChain_sound hf.impl h hv r rfl
        | sum rs =>
          simp only [checkRootProof, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
          obtain ⟨⟨r, hr, hru⟩, hch⟩ := h
          have hu1 : w (path.getLastD v) = 1 := checkChain_sound hf.impl hch hv _ rfl
          refine ⟨r, hr, ?_⟩
          rw [hru, hu1]
          exact one_ne_zero
    | v, .multi path via subs, h, hv => by
        simp only [checkRootProof, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
          List.all_eq_true] at h
        obtain ⟨⟨⟨hch, ⟨P, hPmem, hPeq⟩⟩, hviaBool⟩, hsubs⟩ := h
        have hu1 : w (path.getLastD v) = 1 := checkChain_sound hf.impl hch hv _ rfl
        have hP1 : (P.map w).sum = 1 := hf.multiImpl _ P hPmem hu1
        have hPne : (P.map w).sum ≠ 0 := by rw [hP1]; exact one_ne_zero
        obtain ⟨p, hpP, hwp⟩ := exists_ne_zero_of_sum_ne_zero hPne
        rw [hPeq] at hpP
        have hp1 : w p = 1 := (hb p (hviaBool p hpP)).resolve_left hwp
        exact checkRootProofList_sound hb hf hsubs p hpP hp1

  theorem checkRootProofList_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) {root : RootCond} :
      ∀ {vs : List Var} {rps : RootProofList},
        checkRootProofList boolSet f root vs rps = true →
        ∀ v ∈ vs, w v = 1 → root.holds w
    | [], .nil, _, _, hv, _ => by cases hv
    | [], .cons _ _, h, _, _, _ => by simp [checkRootProofList] at h
    | _ :: _, .nil, h, _, _, _ => by simp [checkRootProofList] at h
    | x :: vs, .cons p ps, h, v, hv, hv1 => by
        simp only [checkRootProofList, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact checkRootProof_sound hb hf h.1 hv1
        · exact checkRootProofList_sound hb hf h.2 v hv' hv1
end

omit [DecidableEq F] in
private theorem checkMultiImplChainList_sound {w : Var → F} {implSet : Std.HashSet (Var × Var)}
    (hi : ImplSound w implSet) {r : Var} :
    ∀ {ps : List Var} {paths : List (List Var)},
      checkMultiImplChainList implSet r ps paths = true →
      ∀ p ∈ ps, w p = 1 → w r = 1
  | [], [], _, _, hp, _ => by cases hp
  | [], _ :: _, h, _, _, _ => by simp [checkMultiImplChainList] at h
  | _ :: _, [], h, _, _, _ => by simp [checkMultiImplChainList] at h
  | x :: ps, path :: paths, h, p, hp, hp1 => by
      simp only [checkMultiImplChainList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact checkChain_sound hi h.1 hp1 r rfl
      · exact checkMultiImplChainList_sound hi h.2 p hp' hp1

omit [DecidableEq F] in
private theorem checkMultiImplCollapse_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    {c r : Var} {P : List Var} {paths : List (List Var)}
    (h : checkMultiImplCollapse boolSet f c P r paths = true) (hc1 : w c = 1) :
    w r = 1 := by
  simp only [checkMultiImplCollapse, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨Q, hQmem, hQeq⟩, hPbool⟩, hchains⟩ := h
  have hQ1 : (Q.map w).sum = 1 := hf.multiImpl c Q hQmem hc1
  have hQne : (Q.map w).sum ≠ 0 := by rw [hQ1]; exact one_ne_zero
  obtain ⟨p, hpQ, hwp⟩ := exists_ne_zero_of_sum_ne_zero hQne
  rw [hQeq] at hpQ
  have hp1 : w p = 1 := (hb p (hPbool p hpQ)).resolve_left hwp
  exact checkMultiImplChainList_sound hf.impl hchains p hpQ hp1

omit [DecidableEq F] in
private theorem applyMultiImplCollapses_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) :
    ∀ (props : List (Var × List Var × Var × List (List Var))) (f : Facts F),
      FactsSound w f → FactsSound w (applyMultiImplCollapses boolSet props f)
  | [], _, hf => hf
  | (c, P, r, paths) :: rest, f, hf => by
      unfold applyMultiImplCollapses
      simp only [List.foldl_cons]
      apply applyMultiImplCollapses_sound hb rest
      split
      · rename_i hchk
        refine FactsSound.addImpls_sound hf fun u hu hu1 => ?_
        simp only [List.mem_singleton] at hu
        subst hu
        exact checkMultiImplCollapse_sound hb hf hchk hu1
      · exact hf

omit [DecidableEq F] in
theorem closeMultiImplToParents_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) :
    ∀ (n : Nat) (f : Facts F), FactsSound w f →
      FactsSound w (closeMultiImplToParents boolSet n f)
  | 0, _, hf => hf
  | n + 1, f, hf => by
      unfold closeMultiImplToParents
      dsimp only
      split
      · exact hf
      · have hf' := applyMultiImplCollapses_sound hb (proposeMultiImplCollapses boolSet f) f hf
        split
        · exact hf'
        · exact closeMultiImplToParents_sound hb n _ hf'

omit [DecidableEq F] in
private theorem guardValid_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) {u : Var} {P : List Var}
    (h : guardValid boolSet f u P = true) (hu1 : w u = 1) :
    ∃ p ∈ P, w p = 1 := by
  simp only [guardValid, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    List.any_eq_true, List.all_eq_true] at h
  rcases h with (rfl | himpl) | ⟨⟨R, hRmem, hReq⟩, hPbool⟩
  · exact ⟨u, List.mem_cons_self .., hu1⟩
  · cases P with
    | nil => simp at himpl
    | cons p rest =>
      cases rest with
      | nil => exact ⟨p, List.mem_cons_self .., hf.impl u p himpl hu1⟩
      | cons _ _ => simp at himpl
  · have hR1 : (R.map w).sum = 1 := hf.multiImpl u R hRmem hu1
    have hRne : (R.map w).sum ≠ 0 := by rw [hR1]; exact one_ne_zero
    obtain ⟨p, hpR, hwp⟩ := exists_ne_zero_of_sum_ne_zero hRne
    rw [hReq] at hpR
    exact ⟨p, hpR, (hb p (hPbool p hpR)).resolve_left hwp⟩

omit [DecidableEq F] in
private theorem checkExclLift_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    {u v : Var} {P Q : List Var}
    (h : checkExclLift boolSet f u v P Q = true) :
    ¬ (w u = 1 ∧ w v = 1) := by
  simp only [checkExclLift, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨_, hP⟩, hQ⟩, hexcl⟩ := h
  intro ⟨hu1, hv1⟩
  obtain ⟨p, hpP, hp1⟩ := guardValid_sound hb hf hP hu1
  obtain ⟨q, hqQ, hq1⟩ := guardValid_sound hb hf hQ hv1
  exact pairExcl_sound hf.excl hf.clique (hexcl p hpP q hqQ) ⟨hp1, hq1⟩

omit [DecidableEq F] in
private theorem applyExclLifts_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) :
    ∀ (props : List (Var × Var × List Var × List Var)) (f : Facts F),
      FactsSound w f → FactsSound w (applyExclLifts boolSet props f)
  | [], _, hf => hf
  | (u, v, P, Q) :: rest, f, hf => by
      unfold applyExclLifts
      simp only [List.foldl_cons]
      apply applyExclLifts_sound hb rest
      split
      · rename_i hchk
        refine FactsSound.addExclPairs_sound hf fun x hx y hy _ => ?_
        simp only [List.mem_singleton] at hx hy
        subst hx; subst hy
        exact checkExclLift_sound hb hf hchk
      · exact hf

omit [DecidableEq F] in
theorem closeMultiImplExcl_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) (focusVars : List Var) :
    ∀ (n : Nat) (f : Facts F), FactsSound w f →
      FactsSound w (closeMultiImplExcl boolSet focusVars n f)
  | 0, _, hf => hf
  | n + 1, f, hf => by
      unfold closeMultiImplExcl
      dsimp only
      split
      · exact hf
      · have hf' := applyExclLifts_sound hb (proposeExclLifts boolSet f focusVars) f hf
        split
        · exact hf'
        · exact closeMultiImplExcl_sound hb focusVars n _ hf'

omit [DecidableEq F] in
private theorem checkForcedZero_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) {u : Var} {P : List Var}
    (h : checkForcedZero boolSet f u P = true) : w u = 0 := by
  simp only [checkForcedZero, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨huBool, hguard⟩, hPforced⟩ := h
  rcases hb u huBool with hu0 | hu1
  · exact hu0
  · exfalso
    rcases hguard with himpl | ⟨Q, hQmem, hQeq⟩
    · cases P with
      | nil => simp at himpl
      | cons p rest =>
        cases rest with
        | nil =>
          have hp1 : w p = 1 := hf.impl u p himpl hu1
          have hp0 : w p = 0 := hf.forced p (hPforced p (List.mem_cons_self ..))
          exact one_ne_zero (hp1.symm.trans hp0)
        | cons _ _ => simp at himpl
    · have hQ1 : (Q.map w).sum = 1 := hf.multiImpl u Q hQmem hu1
      have hQ0 : (Q.map w).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        rw [hQeq] at hp
        exact hf.forced p (hPforced p hp)
      exact one_ne_zero (hQ1.symm.trans hQ0)

omit [DecidableEq F] in
private theorem applyForcedZeros_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) :
    ∀ (props : List (Var × List Var)) (f : Facts F),
      FactsSound w f → FactsSound w (applyForcedZeros boolSet props f)
  | [], _, hf => hf
  | (u, P) :: rest, f, hf => by
      unfold applyForcedZeros
      simp only [List.foldl_cons]
      apply applyForcedZeros_sound hb rest
      split
      · rename_i hchk
        refine FactsSound.addForcedVars_sound hf fun x hx => ?_
        simp only [List.mem_singleton] at hx
        subst hx
        exact checkForcedZero_sound hb hf hchk
      · exact hf

omit [DecidableEq F] in
theorem closeForcedZeros_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) :
    ∀ (n : Nat) (f : Facts F), FactsSound w f →
      FactsSound w (closeForcedZeros boolSet n f)
  | 0, _, hf => hf
  | n + 1, f, hf => by
      unfold closeForcedZeros
      dsimp only
      split
      · exact hf
      · have hf' := applyForcedZeros_sound hb (proposeForcedZeros boolSet f) f hf
        split
        · exact hf'
        · exact closeForcedZeros_sound hb n _ hf'

omit [DecidableEq F] in
theorem addSignedVars_sum (w : Var → F) (sign : F) :
    ∀ (rs : List Var) (acc : List (Var × F)),
      ((addSignedVars sign rs acc).map fun t => t.2 * w t.1).sum =
        sign * (rs.map w).sum + (acc.map fun t => t.2 * w t.1).sum
  | [], acc => by simp [addSignedVars]
  | r :: rs, acc => by
      simp only [addSignedVars, List.map_cons, List.sum_cons]
      rw [addSignedVars_sum w sign rs ((r, sign) :: acc)]
      simp only [List.map_cons, List.sum_cons]
      ring

omit [DecidableEq F] in
mutual
  theorem certCollect_sum (w : Var → F) (sign : F) :
      ∀ (cert : SignedCert) (acc : List (Var × F)),
        ((certCollect sign cert acc).map fun t => t.2 * w t.1).sum =
          sign * SignedCert.denote w cert + (acc.map fun t => t.2 * w t.1).sum
    | .zero, acc => by simp [certCollect, SignedCert.denote]
    | .var v _, acc => by simp [certCollect, SignedCert.denote]
    | .diff v _ sub, acc => by
        simp only [certCollect, SignedCert.denote]
        rw [certCollect_sum w (-sign) sub ((v, sign) :: acc)]
        simp only [List.map_cons, List.sum_cons]
        ring
    | .sumDiff rs _ _ sub, acc => by
        simp only [certCollect, SignedCert.denote]
        rw [certCollect_sum w (-sign) sub (addSignedVars sign rs acc),
            addSignedVars_sum w sign rs acc]
        ring
    | .clique _ branches, acc => by
        simp only [certCollect, SignedCert.denote]
        exact certCollectBranches_sum w sign branches acc
    | .pairs branches, acc => by
        simp only [certCollect, SignedCert.denote]
        exact certCollectBranches_sum w sign branches acc
    | .groupClique _ groups, acc => by
        simp only [certCollect, SignedCert.denote]
        exact certCollectGroups_sum w sign groups acc

  theorem certCollectBranches_sum (w : Var → F) (sign : F) :
      ∀ (branches : SignedBranches) (acc : List (Var × F)),
        ((certCollectBranches sign branches acc).map fun t => t.2 * w t.1).sum =
          sign * SignedBranches.denote w branches + (acc.map fun t => t.2 * w t.1).sum
    | .nil, acc => by simp [certCollectBranches, SignedBranches.denote]
    | .cons _ _ sub rest, acc => by
        simp only [certCollectBranches, SignedBranches.denote]
        rw [certCollectBranches_sum w sign rest (certCollect sign sub acc),
            certCollect_sum w sign sub acc]
        ring

  theorem certCollectGroups_sum (w : Var → F) (sign : F) :
      ∀ (groups : SignedGroups) (acc : List (Var × F)),
        ((certCollectGroups sign groups acc).map fun t => t.2 * w t.1).sum =
          sign * SignedGroups.denote w groups + (acc.map fun t => t.2 * w t.1).sum
    | .nil, acc => by simp [certCollectGroups, SignedGroups.denote]
    | .cons _ _ sub rest, acc => by
        simp only [certCollectGroups, SignedGroups.denote]
        rw [certCollectGroups_sum w sign rest (certCollect sign sub acc),
            certCollect_sum w sign sub acc]
        ring
end

omit [DecidableEq F] in
mutual
  theorem checkSignedCert_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) :
      ∀ (root : RootCond) (cert : SignedCert),
        checkSignedCert boolSet f root cert = true →
        (SignedCert.denote w cert = 0 ∨ SignedCert.denote w cert = 1) ∧
          (SignedCert.denote w cert = 1 → root.holds w)
    | _, .zero, _ => ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h)⟩
    | root, .var v rp, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        exact ⟨hb v h.1, fun hv1 => checkRootProof_sound hb hf h.2 hv1⟩
    | root, .diff v rp sub, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        obtain ⟨⟨hbv, hch⟩, hsub⟩ := h
        obtain ⟨hsbool, hsim⟩ := checkSignedCert_sound hb hf (.var v) sub hsub
        simp only [SignedCert.denote]
        rcases hb v hbv with hv0 | hv1
        · have hs0 : SignedCert.denote w sub = 0 := by
            rcases hsbool with h0 | h1
            · exact h0
            · have hv1' : w v = 1 := hsim h1
              exact False.elim (one_ne_zero (hv0 ▸ hv1').symm)
          rw [hv0, hs0, sub_zero]
          exact ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h)⟩
        · rw [hv1]
          refine ⟨?_, fun _ => checkRootProof_sound hb hf hch hv1⟩
          rcases hsbool with h0 | h1
          · rw [h0, sub_zero]; exact Or.inr rfl
          · rw [h1, sub_self]; exact Or.inl rfl
    | root, .sumDiff rs cid? rps sub, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hndb, hboolb⟩, hexclb⟩, hrootb⟩, hsub⟩ := h
        have hnd : rs.Nodup := fastNodup_sound hndb
        have hbits : ∀ r ∈ rs, w r = 0 ∨ w r = 1 :=
          fun r hr => hb r ((List.all_eq_true.mp hboolb) r hr)
        have hsum01 : ((rs.map w).sum = 0 ∨ (rs.map w).sum = 1) ∧
            ((rs.map w).sum = 0 → ∀ r ∈ rs, w r = 0) := by
          cases cid? with
          | none =>
            exact ⟨sum_bool_of_allPairsExclFlex hf.excl hf.clique hbits hexclb,
              fun hz => all_zero_of_sum_zero_of_allPairsExclFlex hf.excl hf.clique hbits hexclb hz⟩
          | some cid =>
            have hcidAll : ∀ r ∈ rs, cid ∈ f.cliqueOf.getD r [] := by
              intro r hr
              obtain ⟨cid', hmem, hceq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hexclb) r hr)
              exact beq_iff_eq.mp hceq ▸ hmem
            have hex : ∀ x ∈ rs, ∀ y ∈ rs, x ≠ y → ¬ (w x = 1 ∧ w y = 1) :=
              fun x hx y hy hne => hf.clique x y cid hne (hcidAll x hx) (hcidAll y hy)
            exact ⟨sum_bool_of_pairwiseExcl hnd hbits hex,
              fun hz => all_zero_of_sum_zero_of_excl hnd hbits hex hz⟩
        obtain ⟨hsbool, hsim⟩ := checkSignedCert_sound hb hf (.sum rs) sub hsub
        simp only [SignedCert.denote]
        rcases hsum01.1 with hr0 | hr1
        · have hall0 := hsum01.2 hr0
          have hs0 : SignedCert.denote w sub = 0 := by
            rcases hsbool with h0 | h1
            · exact h0
            · obtain ⟨r, hr, hne⟩ := hsim h1
              exact False.elim (hne (hall0 r hr))
          rw [hr0, hs0, sub_zero]
          exact ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h)⟩
        · have hne0 : (rs.map w).sum ≠ 0 := by rw [hr1]; exact one_ne_zero
          obtain ⟨r, hr, hrne⟩ := exists_ne_zero_of_sum_ne_zero hne0
          have hr_eq1 : w r = 1 := (hbits r hr).resolve_left hrne
          rw [hr1]
          refine ⟨?_, fun _ => checkRootProofList_sound hb hf hrootb r hr hr_eq1⟩
          rcases hsbool with h0 | h1
          · rw [h0, sub_zero]; exact Or.inr rfl
          · rw [h1, sub_self]; exact Or.inl rfl
    | root, .clique cid branches, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        simp only [SignedCert.denote]
        have hnd := fastNodup_sound h.1
        have hres := checkCliqueBranches_sound hb hf root cid branches hnd h.2
        exact ⟨hres.1, hres.2.1⟩
    | root, .pairs branches, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        simp only [SignedCert.denote]
        have hres := checkPairBranches_sound hb hf root branches h.1 h.2
        exact ⟨hres.1, hres.2.1⟩
    | root, .groupClique cid groups, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        simp only [SignedCert.denote]
        have hnd := fastNodup_sound h.1
        have hres := checkGroupBranches_sound hb hf root cid groups hnd h.2
        exact ⟨hres.1, hres.2.1⟩

  theorem checkCliqueBranches_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) :
      ∀ (root : RootCond) (cid : Nat) (branches : SignedBranches),
        branches.vars.Nodup →
        checkCliqueBranches boolSet f root cid branches = true →
        (SignedBranches.denote w branches = 0 ∨ SignedBranches.denote w branches = 1) ∧
          (SignedBranches.denote w branches = 1 → root.holds w) ∧
          (∀ u, u ∉ branches.vars → cid ∈ f.cliqueOf.getD u [] → w u = 1 →
            SignedBranches.denote w branches = 0)
    | _, _, .nil, _, _ =>
        ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h), fun _ _ _ _ => rfl⟩
    | root, cid, .cons b rp sub rest, hnd, h => by
        simp only [checkCliqueBranches, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨cid', hbcid, hceq⟩, hbch⟩, hsub⟩, hrest⟩ := h
        rw [hceq] at hbcid
        simp only [SignedBranches.vars, List.nodup_cons] at hnd
        obtain ⟨hb_notin, hnd_rest⟩ := hnd
        obtain ⟨hsbool, hsim⟩ := checkSignedCert_sound hb hf (.var b) sub hsub
        obtain ⟨hrbool, hrim, hrzero⟩ := checkCliqueBranches_sound hb hf root cid rest hnd_rest hrest
        simp only [SignedBranches.denote, SignedBranches.vars]
        have hzeroAll : ∀ u, u ∉ b :: rest.vars → cid ∈ f.cliqueOf.getD u [] → w u = 1 →
            SignedCert.denote w sub + SignedBranches.denote w rest = 0 := by
          intro u hu_not hu_cid hu1
          have hub : u ≠ b := fun heq => hu_not (heq ▸ List.mem_cons_self ..)
          have hu_rest : u ∉ rest.vars := fun hmem => hu_not (List.mem_cons_of_mem _ hmem)
          have hsub0 : SignedCert.denote w sub = 0 := by
            rcases hsbool with h0 | h1
            · exact h0
            · exact False.elim (hf.clique u b cid hub hu_cid hbcid ⟨hu1, hsim h1⟩)
          rw [hsub0, hrzero u hu_rest hu_cid hu1, add_zero]
        rcases hsbool with h0 | h1
        · rw [h0, zero_add]
          exact ⟨hrbool, hrim, fun u hu => by simpa [h0, zero_add] using hzeroAll u hu⟩
        · have hb1 : w b = 1 := hsim h1
          have hr0 : SignedBranches.denote w rest = 0 := hrzero b hb_notin hbcid hb1
          rw [h1, hr0, add_zero]
          refine ⟨Or.inr rfl, fun _ => checkRootProof_sound hb hf hbch hb1, ?_⟩
          intro u hu_not hu_cid hu1
          have hub : u ≠ b := fun heq => hu_not (heq ▸ List.mem_cons_self ..)
          exact False.elim (hf.clique u b cid hub hu_cid hbcid ⟨hu1, hb1⟩)

  theorem checkPairBranches_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) :
      ∀ (root : RootCond) (branches : SignedBranches),
        allPairsExclFlex f.exclPairs f.cliqueOf branches.vars = true →
        checkPairBranches boolSet f root branches = true →
        (SignedBranches.denote w branches = 0 ∨ SignedBranches.denote w branches = 1) ∧
          (SignedBranches.denote w branches = 1 → root.holds w) ∧
          (∀ u, (∀ b ∈ branches.vars, pairExcl f.exclPairs f.cliqueOf u b = true) →
            w u = 1 → SignedBranches.denote w branches = 0)
    | _, .nil, _, _ =>
        ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h), fun _ _ _ => rfl⟩
    | root, .cons b rp sub rest, hpairs, h => by
        simp only [SignedBranches.vars, allPairsExclFlex, Bool.and_eq_true, List.all_eq_true] at hpairs
        obtain ⟨hb_excl, hp_rest⟩ := hpairs
        simp only [checkPairBranches, Bool.and_eq_true] at h
        obtain ⟨⟨hbch, hsub⟩, hrest⟩ := h
        obtain ⟨hsbool, hsim⟩ := checkSignedCert_sound hb hf (.var b) sub hsub
        obtain ⟨hrbool, hrim, hrzero⟩ := checkPairBranches_sound hb hf root rest hp_rest hrest
        simp only [SignedBranches.denote, SignedBranches.vars]
        have hzeroAll : ∀ u, (∀ x ∈ b :: rest.vars, pairExcl f.exclPairs f.cliqueOf u x = true) →
            w u = 1 → SignedCert.denote w sub + SignedBranches.denote w rest = 0 := by
          intro u hu_all hu1
          have hsub0 : SignedCert.denote w sub = 0 := by
            rcases hsbool with h0 | h1
            · exact h0
            · exact False.elim (pairExcl_sound hf.excl hf.clique
                (hu_all b (List.mem_cons_self ..)) ⟨hu1, hsim h1⟩)
          rw [hsub0, hrzero u (fun x hx => hu_all x (List.mem_cons_of_mem _ hx)) hu1, add_zero]
        rcases hsbool with h0 | h1
        · rw [h0, zero_add]
          exact ⟨hrbool, hrim, fun u hu => by simpa [h0, zero_add] using hzeroAll u hu⟩
        · have hb1 : w b = 1 := hsim h1
          have hr0 : SignedBranches.denote w rest = 0 := hrzero b hb_excl hb1
          rw [h1, hr0, add_zero]
          refine ⟨Or.inr rfl, fun _ => checkRootProof_sound hb hf hbch hb1, ?_⟩
          intro u hu_all hu1
          exact False.elim (pairExcl_sound hf.excl hf.clique
            (hu_all b (List.mem_cons_self ..)) ⟨hu1, hb1⟩)

  theorem checkGroupBranches_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) :
      ∀ (root : RootCond) (cid : Nat) (groups : SignedGroups),
        groups.allVars.Nodup →
        checkGroupBranches boolSet f root cid groups = true →
        (SignedGroups.denote w groups = 0 ∨ SignedGroups.denote w groups = 1) ∧
          (SignedGroups.denote w groups = 1 → root.holds w) ∧
          (∀ u, u ∉ groups.allVars → cid ∈ f.cliqueOf.getD u [] → w u = 1 →
            SignedGroups.denote w groups = 0)
    | _, _, .nil, _, _ =>
        ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h), fun _ _ _ _ => rfl⟩
    | root, cid, .cons bs rps sub rest, hnd, h => by
        simp only [checkGroupBranches, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hbsBool, hbsCid⟩, hbRoot⟩, hsub⟩, hrest⟩ := h
        have hbits : ∀ b ∈ bs, w b = 0 ∨ w b = 1 :=
          fun b hbm => hb b ((List.all_eq_true.mp hbsBool) b hbm)
        have hcids : ∀ b ∈ bs, cid ∈ f.cliqueOf.getD b [] := by
          intro b hbm
          obtain ⟨cid', hmem, hceq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hbsCid) b hbm)
          exact beq_iff_eq.mp hceq ▸ hmem
        simp only [SignedGroups.allVars] at hnd
        have hndApp := List.nodup_append.mp hnd
        have hnd_rest : rest.allVars.Nodup := hndApp.2.1
        have hdisj : ∀ b ∈ bs, b ∉ rest.allVars := fun b hb hm => hndApp.2.2 b hb b hm rfl
        obtain ⟨hsbool, hsim⟩ := checkSignedCert_sound hb hf (.sum bs) sub hsub
        obtain ⟨hrbool, hrim, hrzero⟩ := checkGroupBranches_sound hb hf root cid rest hnd_rest hrest
        simp only [SignedGroups.denote, SignedGroups.allVars]
        have hzeroAll : ∀ u, u ∉ bs ++ rest.allVars → cid ∈ f.cliqueOf.getD u [] → w u = 1 →
            SignedCert.denote w sub + SignedGroups.denote w rest = 0 := by
          intro u hu_not hu_cid hu1
          have hu_bs : u ∉ bs := fun hm => hu_not (List.mem_append_left _ hm)
          have hu_rest : u ∉ rest.allVars := fun hm => hu_not (List.mem_append_right _ hm)
          have hsub0 : SignedCert.denote w sub = 0 := by
            rcases hsbool with h0 | h1
            · exact h0
            · obtain ⟨b, hbm, hbne⟩ := hsim h1
              have hb1 : w b = 1 := (hbits b hbm).resolve_left hbne
              have hub : u ≠ b := fun heq => hu_bs (heq ▸ hbm)
              exact False.elim (hf.clique u b cid hub hu_cid (hcids b hbm) ⟨hu1, hb1⟩)
          rw [hsub0, hrzero u hu_rest hu_cid hu1, add_zero]
        rcases hsbool with h0 | h1
        · rw [h0, zero_add]
          exact ⟨hrbool, hrim, fun u hu => by simpa [h0, zero_add] using hzeroAll u hu⟩
        · obtain ⟨b, hbm, hbne⟩ := hsim h1
          have hb1 : w b = 1 := (hbits b hbm).resolve_left hbne
          have hr0 : SignedGroups.denote w rest = 0 := hrzero b (hdisj b hbm) (hcids b hbm) hb1
          rw [h1, hr0, add_zero]
          refine ⟨Or.inr rfl, fun _ => checkRootProofList_sound hb hf hbRoot b hbm hb1, ?_⟩
          intro u hu_not hu_cid hu1
          have hu_bs : u ∉ bs := fun hm => hu_not (List.mem_append_left _ hm)
          have hub : u ≠ b := fun heq => hu_bs (heq ▸ hbm)
          exact False.elim (hf.clique u b cid hub hu_cid (hcids b hbm) ⟨hu1, hb1⟩)
end

theorem checkDirectBool_sound {w : Var → F} {f : Facts F} {a : List (Var × F) × F}
    (hf : FactsSound w f) (h : checkDirectBool f a = true) :
    affineDenote w a = 0 ∨ affineDenote w a = 1 :=
  checkDirectBoolMap_sound hf.direct h

private theorem pmAffineOf_sound {a : List (Var × F) × F} {pos neg : List Var} {r : F}
    (h : pmAffineOf a = some (pos, neg, r)) :
    pos.Nodup ∧ neg.Nodup ∧ ∀ w : Var → F, affineDenote w a = 0 → (pos.map w).sum - (neg.map w).sum = r := by
  unfold pmAffineOf at h
  cases ha : a.1 with
  | nil => simp [ha] at h
  | cons hd rest =>
    rcases hd with ⟨v0, k0⟩
    simp only [ha] at h
    split at h
    · cases h
    · rename_i hne0
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne0
      obtain ⟨hk0, hneq⟩ := hne0
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        obtain ⟨hall, hasc⟩ := hcond
        have hndAll : (a.1.map Prod.fst).Nodup := ha ▸ isStrictAsc_nodup hasc
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hsubP : (((v0, k0) :: rest).filter (fun t => t.2 == k0) |>.map Prod.fst).Sublist (a.1.map Prod.fst) := by
            rw [ha]; exact List.Sublist.map Prod.fst List.filter_sublist
          have hsubN : (((v0, k0) :: rest).filter (fun t => t.2 == -k0) |>.map Prod.fst).Sublist (a.1.map Prod.fst) := by
            rw [ha]; exact List.Sublist.map Prod.fst List.filter_sublist
          refine ⟨hndAll.sublist hsubP, hndAll.sublist hsubN, fun w hzero => ?_⟩
          unfold affineDenote at hzero
          rw [ha, sum_partition_pm hneq w ((v0, k0) :: rest) hall] at hzero
          have hmul : k0 * ((((v0, k0) :: rest).filter (fun t => t.2 == k0) |>.map Prod.fst |>.map w).sum -
              (((v0, k0) :: rest).filter (fun t => t.2 == -k0) |>.map Prod.fst |>.map w).sum) = -a.2 := by
            linear_combination hzero
          have hres := congrArg (· * k0⁻¹) hmul
          rw [mul_comm k0, mul_assoc, mul_inv_cancel₀ hk0, mul_one] at hres
          exact hres
        · cases h
      · cases h

omit [DecidableEq F] in
private theorem sum_ones_eq (w : Var → F) :
    ∀ vs : List Var, ((vs.map fun v => (v, (1 : F))).map fun t => t.2 * w t.1).sum = (vs.map w).sum
  | [] => rfl
  | _ :: rest => by simp only [List.map_cons, List.sum_cons, one_mul, sum_ones_eq w rest]

omit [DecidableEq F] in
private theorem sum_neg_ones_eq (w : Var → F) :
    ∀ vs : List Var, ((vs.map fun v => (v, (-1 : F))).map fun t => t.2 * w t.1).sum = -(vs.map w).sum
  | [] => by simp
  | _ :: rest => by simp only [List.map_cons, List.sum_cons, neg_one_mul, sum_neg_ones_eq w rest]; ring

omit [DecidableEq F] in
private theorem sum_all_coeff_eq (w : Var → F) (c : F) :
    ∀ (ts : List (Var × F)), (∀ t ∈ ts, t.2 = c) →
      (ts.map fun t => t.2 * w t.1).sum = c * ((ts.map Prod.fst).map w).sum
  | [], _ => by simp
  | t :: rest, hall => by
      have ht := hall t (List.mem_cons_self ..)
      have hrest := sum_all_coeff_eq w c rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, ht, hrest]
      ring

private theorem isKnownBoolSum_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {P : List Var} {w : Var → F}
    (hnd : P.Nodup) (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : isKnownBoolSum boolSet f P = true) :
    (P.map w).sum = 0 ∨ (P.map w).sum = 1 := by
  unfold isKnownBoolSum at h
  cases hP : P with
  | nil => exact Or.inl rfl
  | cons p0 rest =>
    cases hrest : rest with
    | nil =>
      simp only [hP, hrest] at h
      simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hb p0 h
    | cons p1 rest' =>
      simp only [hP, hrest] at h
      split at h
      · rename_i hdir
        have hd := checkDirectBool_sound hf hdir
        unfold affineDenote at hd
        dsimp only at hd
        rw [sum_ones_eq w (p0 :: p1 :: rest'), add_zero] at hd
        exact hd
      · split at h
        · rename_i hall
          have hbits : ∀ v ∈ p0 :: p1 :: rest', w v = 0 ∨ w v = 1 :=
            fun v hv => hb v ((List.all_eq_true.mp hall) v hv)
          split at h
          · rename_i hclq
            obtain ⟨cid, hcid0, hcidRest⟩ := List.any_eq_true.mp hclq
            have hcidAll : ∀ v ∈ p0 :: p1 :: rest', cid ∈ f.cliqueOf.getD v [] := by
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hcid0
              · obtain ⟨cid', hmem, hceq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hcidRest) v hv')
                rw [beq_iff_eq.mp hceq] at hmem
                exact hmem
            have hnd' : (p0 :: p1 :: rest').Nodup := by rw [← hrest, ← hP]; exact hnd
            exact sum_bool_of_pairwiseExcl hnd' hbits fun x hx y hy hne =>
              hf.clique x y cid hne (hcidAll x hx) (hcidAll y hy)
          · simp only [Bool.and_eq_true] at h
            exact sum_bool_of_allPairsExclFlex hf.excl hf.clique hbits h.2
        · cases h

omit [DecidableEq F] in
private theorem addParentImpls_sound {f : Facts F} {A P : List Var} {cond : Bool} {w : Var → F}
    (hf : FactsSound w f)
    (h : cond = true → ∀ a ∈ A, w a = 1 → (P.map w).sum = 1) :
    FactsSound w (addParentImpls f A P cond) := by
  unfold addParentImpls
  cases cond with
  | false => exact hf
  | true =>
    cases P with
    | nil => exact hf
    | cons p rest =>
      cases rest with
      | nil =>
        apply hf.addImpls_sound
        intro a ha ha1
        have h1 := h rfl a ha ha1
        simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h1
      | cons _ _ =>
        exact hf.addMultiImpls_sound (h rfl)

private theorem recordMixedFormA_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {A P N : List Var} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hndA : A.Nodup) (hndP : P.Nodup) (hndN : N.Nodup)
    (hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1) (hbitsN : ∀ v ∈ N, w v = 0 ∨ w v = 1)
    (hnoA : noRootFrom 1 A.length (0 : F) = true)
    (hor : (A.map w).sum = 0 ∨ (P.map w).sum = 1 + (N.map w).sum) :
    FactsSound w (recordMixedFormA boolSet f A P N) := by
  unfold recordMixedFormA
  by_cases hcond : (isKnownBoolSum boolSet f P &&
      noRootFrom 1 N.length (0 : F) && noRootFrom 1 N.length (-1 : F)) = true
  · rw [if_pos hcond]
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨hPbool, hnoN0⟩, hnoNm1⟩ := hcond
    have hP01 := isKnownBoolSum_sound hndP hb hf hPbool
    let f1 :=
      if A.length * N.length ≤ 4096 || A.length ≤ 4 || N.length ≤ 4 then
        f.addExclPairs A N
      else f
    have hf1 : FactsSound w f1 := by
      dsimp only [f1]; split
      · apply hf.addExclPairs_sound
        intro a ha n hn _ ⟨ha1, hn1⟩
        rcases hor with hA0 | hPN
        · exact sum_ne_of_one_mem hndA hbitsA hnoA ha ha1 hA0
        · rcases hP01 with hP0 | hP1
          · have hNm1 : (N.map w).sum = -1 := by linear_combination hP0 - hPN
            exact sum_ne_of_one_mem hndN hbitsN hnoNm1 hn hn1 hNm1
          · have hN0 : (N.map w).sum = 0 := by linear_combination hP1 - hPN
            exact sum_ne_of_one_mem hndN hbitsN hnoN0 hn hn1 hN0
      · exact hf
    apply addParentImpls_sound hf1
    intro hno0 a ha ha1
    rcases hor with hA0 | hPN
    · exact False.elim (sum_ne_of_one_mem hndA hbitsA hnoA ha ha1 hA0)
    · rcases hP01 with hP0 | hP1
      · have hNm1 : (N.map w).sum = -1 := by linear_combination hP0 - hPN
        obtain ⟨hsum, hle⟩ := sum_eq_card_bits hndN hbitsN
        rw [hsum] at hNm1
        exact False.elim (noRootFrom_spec hno0 (Nat.zero_le _) (by omega) hNm1)
      · exact hP1
  · rw [if_neg hcond]; exact hf

private theorem recordMixedFormB_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {A P N : List Var} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hndA : A.Nodup) (hndP : P.Nodup) (hndN : N.Nodup)
    (hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1) (hbitsN : ∀ v ∈ N, w v = 0 ∨ w v = 1)
    (hnoA : noRootFrom 1 A.length (0 : F) = true)
    (hor : (A.map w).sum = 0 ∨ (P.map w).sum = (N.map w).sum) :
    FactsSound w (recordMixedFormB boolSet f A P N) := by
  unfold recordMixedFormB
  by_cases hcond : (isSubsetSorted A N && isKnownBoolSum boolSet f P &&
      noRootFrom 2 (N.length - 1) (0 : F) && noRootFrom 2 (N.length - 1) (1 : F)) = true
  · rw [if_pos hcond]
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨⟨hsub, hPbool⟩, hnoN0⟩, hnoN1⟩ := hcond
    have hP01 := isKnownBoolSum_sound hndP hb hf hPbool
    have hAN : ∀ v ∈ A, v ∈ N := isSubsetSorted_sound hsub
    have hpair : ∀ a ∈ A, ∀ n ∈ N, a ≠ n → ¬ (w a = 1 ∧ w n = 1) := by
      intro a ha n hn hne ⟨ha1, hn1⟩
      rcases hor with hA0 | hPN
      · exact sum_ne_of_one_mem hndA hbitsA hnoA ha ha1 hA0
      · rcases hP01 with hP0 | hP1
        · exact sum_ne_of_two_mem hndN hbitsN hnoN0 (hAN a ha) hn hne ha1 hn1 (hPN.symm.trans hP0)
        · exact sum_ne_of_two_mem hndN hbitsN hnoN1 (hAN a ha) hn hne ha1 hn1 (hPN.symm.trans hP1)
    let f1 := f.addClique A
    have hf1 : FactsSound w f1 := hf.addClique_sound fun x hx y hy hne => hpair x hx y (hAN y hy) hne
    let f2 :=
      if A.length * N.length ≤ 4096 || A.length ≤ 4 || N.length ≤ 4 then
        f1.addExclPairs A N
      else f1
    have hf2 : FactsSound w f2 := by
      dsimp only [f2]; split
      · exact hf1.addExclPairs_sound hpair
      · exact hf1
    apply addParentImpls_sound hf2
    intro hno1 a ha ha1
    rcases hor with hA0 | hPN
    · exact False.elim (sum_ne_of_one_mem hndA hbitsA hnoA ha ha1 hA0)
    · rcases hP01 with hP0 | hP1
      · exact False.elim (sum_ne_of_one_mem hndN hbitsN hno1 (hAN a ha) ha1 (hPN.symm.trans hP0))
      · exact hP1
  · rw [if_neg hcond]; exact hf

private theorem recordMixedPair_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {affU affPM : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hprod : affineDenote w affU * affineDenote w affPM = 0) :
    FactsSound w (recordMixedPair boolSet f affU affPM) := by
  unfold recordMixedPair
  cases hu : uniformOf affU with
  | none => simp [hu]; exact hf
  | some pU =>
    rcases pU with ⟨A, ra⟩
    cases hp : pmAffineOf affPM with
    | none => simp [hu, hp]; exact hf
    | some tPM =>
      rcases tPM with ⟨pos, neg, r⟩
      simp only [hu, hp]
      by_cases hcond : (ra == 0 && A.all boolSet.contains && pos.all boolSet.contains &&
          neg.all boolSet.contains && noRootFrom 1 A.length (0 : F)) = true
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
        obtain ⟨⟨⟨⟨rfl, hbA⟩, hbPos⟩, hbNeg⟩, hnoA⟩ := hcond
        obtain ⟨hndA, hsumA⟩ := uniformOf_sound hu
        obtain ⟨hndPos, hndNeg, hdiff⟩ := pmAffineOf_sound hp
        have hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbA v hv)
        have hbitsPos : ∀ v ∈ pos, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbPos v hv)
        have hbitsNeg : ∀ v ∈ neg, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbNeg v hv)
        have hor : (A.map w).sum = 0 ∨ (pos.map w).sum - (neg.map w).sum = r := by
          rcases mul_eq_zero.mp hprod with hl | hr
          · exact Or.inl (hsumA w hl)
          · exact Or.inr (hdiff w hr)
        split
        · rename_i hrm1
          have hreq : r = -1 := beq_iff_eq.mp hrm1
          exact recordMixedFormA_sound hb hf hndA hndNeg hndPos hbitsA hbitsPos hnoA
            (hor.imp_right fun hd => by rw [hreq] at hd; linear_combination -hd)
        · split
          · rename_i hr1
            have hreq : r = 1 := beq_iff_eq.mp hr1
            exact recordMixedFormA_sound hb hf hndA hndPos hndNeg hbitsA hbitsNeg hnoA
              (hor.imp_right fun hd => by rw [hreq] at hd; linear_combination hd)
          · split
            · rename_i hr0
              have hreq : r = 0 := beq_iff_eq.mp hr0
              have hor1 : (A.map w).sum = 0 ∨ (pos.map w).sum = (neg.map w).sum :=
                hor.imp_right fun hd => by rw [hreq] at hd; exact sub_eq_zero.mp hd
              have hf1 := recordMixedFormB_sound hb hf hndA hndPos hndNeg hbitsA hbitsNeg hnoA hor1
              exact recordMixedFormB_sound hb hf1 hndA hndNeg hndPos hbitsA hbitsPos hnoA
                (hor1.imp_right Eq.symm)
            · exact hf
      · rw [if_neg hcond]; exact hf

private theorem collectMixedFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hmul : ∀ p ∈ mulAffs, affineDenote w p.1 * affineDenote w p.2 = 0) :
    FactsSound w (collectMixedFacts boolSet f mulAffs) := by
  unfold collectMixedFacts
  induction mulAffs generalizing f with
  | nil => exact hf
  | cons p rest ih =>
      rcases p with ⟨affA, affB⟩
      have hprod := hmul (affA, affB) (List.mem_cons_self ..)
      have h1 := recordMixedPair_sound hb hf hprod
      have h2 := recordMixedPair_sound hb h1 (by rw [mul_comm]; exact hprod)
      exact ih h2 (fun x hx => hmul x (List.mem_cons_of_mem _ hx))

private theorem isKnownBoolAffWithFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {a : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : isKnownBoolAffWithFacts boolSet f a = true) :
    affineDenote w a = 0 ∨ affineDenote w a = 1 := by
  unfold isKnownBoolAffWithFacts at h
  split at h
  · rename_i h1
    exact isKnownBoolAff_sound hb hf.direct h1
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc h
      obtain ⟨⟨ha2, _⟩, hall⟩ := hc
      have hsum := isKnownBoolSum_sound (fastNodup_sound h.1) hb hf h.2
      unfold affineDenote
      rw [sum_all_coeff_eq w 1 a.1 hall, one_mul, ha2, add_zero]
      exact hsum
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc h
        obtain ⟨⟨ha2, _⟩, hall⟩ := hc
        have hsum := isKnownBoolSum_sound (fastNodup_sound h.1) hb hf h.2
        unfold affineDenote
        rw [sum_all_coeff_eq w (-1) a.1 hall, neg_one_mul, ha2]
        rcases hsum with h0 | h1
        · right; rw [h0]; ring
        · left; rw [h1]; ring
      · cases h

private theorem parentSumOf_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {a : List (Var × F) × F} {P : List Var} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : parentSumOf boolSet f a = some P) (hne : affineDenote w a ≠ 0) :
    (P.map w).sum = 1 := by
  unfold parentSumOf at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨ha2, _⟩, hsign⟩ := hc
    dsimp only at h
    split at h
    · rename_i hok
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hok
      have h01 := isKnownBoolSum_sound (fastNodup_sound hok.1) hb hf hok.2
      unfold affineDenote at hne
      rw [ha2, add_zero] at hne
      have hPne : ((a.1.map Prod.fst).map w).sum ≠ 0 := by
        rcases hsign with hall1 | hallm1
        · rw [sum_all_coeff_eq w 1 a.1 hall1, one_mul] at hne
          exact hne
        · rw [sum_all_coeff_eq w (-1) a.1 hallm1, neg_one_mul] at hne
          intro h0; exact hne (by rw [h0, neg_zero])
      exact h01.resolve_left hPne
    · cases h
  · cases h

private theorem addDirectBoolList_sound {w : Var → F} :
    ∀ (xs : List (List (Var × F) × F)) (f : Facts F),
      FactsSound w f →
      (∀ x ∈ xs, affineDenote w x = 0 ∨ affineDenote w x = 1) →
      FactsSound w (addDirectBoolList f xs)
  | [], _, hf, _ => hf
  | x :: rest, f, hf, hxs =>
      addDirectBoolList_sound rest (f.addDirectBool x)
        (hf.addDirectBool_sound (hxs x (List.mem_cons_self ..)))
        (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

private theorem extractChainCliqueVars_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) :
    ∀ {xs : List (List (Var × F) × F)},
      PairwiseOrtho w xs →
      (∀ u ∈ extractChainCliqueVars boolSet f xs, ∀ v ∈ extractChainCliqueVars boolSet f xs,
        u ≠ v → ¬ (w u = 1 ∧ w v = 1)) ∧
      (∀ u ∈ extractChainCliqueVars boolSet f xs, w u = 1 → ∃ x ∈ xs, affineDenote w x ≠ 0)
  | [], _ =>
      ⟨fun _ h => by simp [extractChainCliqueVars] at h,
       fun _ h => by simp [extractChainCliqueVars] at h⟩
  | x :: rest, ⟨hxOrtho, hrestOrtho⟩ => by
      have ih := extractChainCliqueVars_sound hb hf hrestOrtho
      unfold extractChainCliqueVars
      dsimp only
      cases hu : uniformOf x with
      | none =>
        refine ⟨ih.1, fun u hu hu1 => ?_⟩
        obtain ⟨y, hy, hyne⟩ := ih.2 u hu hu1
        exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩
      | some pair =>
        rcases pair with ⟨A, r⟩
        dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.all_eq_true] at hc
          obtain ⟨⟨⟨rfl, hbA⟩, hno1⟩, hclqA⟩ := hc
          obtain ⟨hndA, hsumA⟩ := uniformOf_sound hu
          have hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbA v hv)
          have hAxne : ∀ u ∈ A, w u = 1 → affineDenote w x ≠ 0 := by
            intro u huA hu1 hx0
            exact sum_ne_of_one_mem hndA hbitsA hno1 huA hu1 (hsumA w hx0)
          have hAclq : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ (w u = 1 ∧ w v = 1) := by
            intro u huA v hvA hne ⟨hu1, hv1⟩
            rcases hclqA with hlen | ⟨⟨hboolA, hno20⟩, hno21⟩
            · cases A with
              | nil => cases huA
              | cons a tl =>
                cases tl with
                | nil =>
                  simp only [List.mem_singleton] at huA hvA
                  exact hne (huA.trans hvA.symm)
                | cons _ _ => simp at hlen
            · rcases isKnownBoolSum_sound hndA hb hf hboolA with h0 | h1
              · exact sum_ne_of_two_mem hndA hbitsA hno20 huA hvA hne hu1 hv1 h0
              · exact sum_ne_of_two_mem hndA hbitsA hno21 huA hvA hne hu1 hv1 h1
          refine ⟨?_, ?_⟩
          · intro u huM v hvM hne ⟨hu1, hv1⟩
            rcases List.mem_append.mp huM with huA | huR <;>
              rcases List.mem_append.mp hvM with hvA | hvR
            · exact hAclq u huA v hvA hne ⟨hu1, hv1⟩
            · have hxne := hAxne u huA hu1
              obtain ⟨y, hy, hyne⟩ := ih.2 v hvR hv1
              exact (hxOrtho y hy).elim hxne hyne
            · have hxne := hAxne v hvA hv1
              obtain ⟨y, hy, hyne⟩ := ih.2 u huR hu1
              exact (hxOrtho y hy).elim hxne hyne
            · exact ih.1 u huR v hvR hne ⟨hu1, hv1⟩
          · intro u huM hu1
            rcases List.mem_append.mp huM with huA | huR
            · exact ⟨x, List.mem_cons_self .., hAxne u huA hu1⟩
            · obtain ⟨y, hy, hyne⟩ := ih.2 u huR hu1
              exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩
        · refine ⟨ih.1, fun u hu hu1 => ?_⟩
          obtain ⟨y, hy, hyne⟩ := ih.2 u hu hu1
          exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩

private theorem extractChainUniformVars_sound {boolSet : Std.HashSet Var} {w : Var → F}
    (hb : BoolSound w boolSet) :
    ∀ {xs : List (List (Var × F) × F)} {u : Var},
      u ∈ extractChainUniformVars boolSet xs → w u = 1 →
      ∃ x ∈ xs, affineDenote w x ≠ 0
  | [], _, hu, _ => by cases hu
  | x :: rest, u, hu, hu1 => by
      unfold extractChainUniformVars at hu
      dsimp only at hu
      cases huni : uniformOf x with
      | none =>
        rw [huni] at hu
        obtain ⟨y, hy, hyne⟩ := extractChainUniformVars_sound hb hu hu1
        exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩
      | some pair =>
        rcases pair with ⟨A, r⟩
        rw [huni] at hu
        dsimp only at hu
        split at hu
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
          obtain ⟨⟨rfl, hbA⟩, hno1⟩ := hc
          rcases List.mem_append.mp hu with huA | huR
          · obtain ⟨hndA, hsumA⟩ := uniformOf_sound huni
            have hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbA v hv)
            exact ⟨x, List.mem_cons_self .., fun hx0 =>
              sum_ne_of_one_mem hndA hbitsA hno1 huA hu1 (hsumA w hx0)⟩
          · obtain ⟨y, hy, hyne⟩ := extractChainUniformVars_sound hb huR hu1
            exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩
        · obtain ⟨y, hy, hyne⟩ := extractChainUniformVars_sound hb hu hu1
          exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩

private theorem applyOneChainFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {xs : List (List (Var × F) × F)} {Pend : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (ho : PairwiseOrtho w xs) (hsum : affineDenote w Pend = (xs.map (affineDenote w)).sum) :
    FactsSound w (applyOneChainFacts boolSet f xs Pend) := by
  unfold applyOneChainFacts
  dsimp only
  let f1 :=
    if isKnownBoolAffWithFacts boolSet f Pend then
      addDirectBoolList f xs
    else if isKnownBoolAffWithFacts boolSet f (negAff Pend) then
      addDirectBoolList f (xs.map negAff)
    else f
  have hf1 : FactsSound w f1 := by
    dsimp only [f1]
    by_cases h1 : isKnownBoolAffWithFacts boolSet f Pend = true
    · rw [if_pos h1]
      have hP01 := isKnownBoolAffWithFacts_sound hb hf h1
      apply addDirectBoolList_sound xs f hf
      intro x hx
      rcases pairwiseOrtho_mem_eq_zero_or_sum ho hsum hx with h0 | heq
      · exact Or.inl h0
      · rw [heq]; exact hP01
    · rw [if_neg h1]
      by_cases h2 : isKnownBoolAffWithFacts boolSet f (negAff Pend) = true
      · rw [if_pos h2]
        have hP01 := isKnownBoolAffWithFacts_sound hb hf h2
        have hno := pairwiseOrtho_map_negAff ho
        have hnsum : affineDenote w (negAff Pend) = ((xs.map negAff).map (affineDenote w)).sum := by
          rw [negAff_denote, map_negAff_sum, hsum]
        apply addDirectBoolList_sound (xs.map negAff) f hf
        intro x hx
        rcases pairwiseOrtho_mem_eq_zero_or_sum hno hnsum hx with h0 | heq
        · exact Or.inl h0
        · rw [heq]; exact hP01
      · rw [if_neg h2]; exact hf
  let cVars := extractChainCliqueVars boolSet f1 xs
  let f2 := if hasCommonClique f1 cVars then f1 else f1.addClique cVars
  have hf2 : FactsSound w f2 := by
    dsimp only [f2]
    split
    · exact hf1
    · exact hf1.addClique_sound (extractChainCliqueVars_sound hb hf1 ho).1
  cases hp : parentSumOf boolSet f2 Pend with
  | none => exact hf2
  | some P =>
    apply addParentImpls_sound hf2
    intro _ a ha ha1
    obtain ⟨x, hx, hxne⟩ := extractChainUniformVars_sound hb ha ha1
    have hPendNe : affineDenote w Pend ≠ 0 := by
      rcases pairwiseOrtho_mem_eq_zero_or_sum ho hsum hx with h0 | heq
      · exact False.elim (hxne h0)
      · rw [← heq]; exact hxne
    exact parentSumOf_sound hb hf2 hp hPendNe

private theorem collectPrefixChainFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {edges : List ((List (Var × F) × F) × (List (Var × F) × F))} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hedge : EdgeMapSound w edgeMap)
    (hedges : ∀ e ∈ edges, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) :
    FactsSound w (collectPrefixChainFacts boolSet f edgeMap edges) := by
  unfold collectPrefixChainFacts
  have hchains := collectPrefixChains_sound (isBoolAff := isKnownBoolAffWithFacts boolSet f)
    hedge hedges
  suffices ∀ (chs : List (List (List (Var × F) × F) × (List (Var × F) × F))) (acc : Facts F),
      FactsSound w acc →
      (∀ ch ∈ chs, PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum) →
      FactsSound w (chs.foldl (fun acc ch => applyOneChainFacts boolSet acc ch.1 ch.2) acc) by
    exact this _ f hf hchains
  intro chs
  induction chs with
  | nil => intro acc hacc _; exact hacc
  | cons ch rest ih =>
      intro acc hacc hcs
      have hc := hcs ch (List.mem_cons_self ..)
      exact ih _ (applyOneChainFacts_sound hb hacc hc.1 hc.2)
        (fun x hx => hcs x (List.mem_cons_of_mem _ hx))

private theorem diffBoolOf_sound {a : List (Var × F) × F} {P N : List Var} {w : Var → F}
    (h : diffBoolOf a = some (P, N))
    (ha01 : affineDenote w a = 0 ∨ affineDenote w a = 1) :
    P.Nodup ∧ N.Nodup ∧ ((P.map w).sum - (N.map w).sum = 0 ∨ (P.map w).sum - (N.map w).sum = 1) := by
  unfold diffBoolOf at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at hc
    obtain ⟨⟨hc01, hneq1⟩, hall⟩ := hc
    have hpart := sum_partition_pm hneq1 w a.1 hall
    simp only [one_mul] at hpart
    dsimp only at h
    split at h
    · rename_i hnd
      simp only [Bool.and_eq_true] at hnd
      have hndPos := fastNodup_sound hnd.1
      have hndNeg := fastNodup_sound hnd.2
      split at h
      · rename_i ha0
        have ha0' : a.2 = 0 := beq_iff_eq.mp ha0
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hndPos, hndNeg, ?_⟩
        unfold affineDenote at ha01
        rw [hpart, ha0', add_zero] at ha01
        exact ha01
      · rename_i haNot0
        have ha1 : a.2 = 1 := hc01.resolve_left (fun hz => haNot0 (beq_iff_eq.mpr hz))
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hndNeg, hndPos, ?_⟩
        unfold affineDenote at ha01
        rw [hpart, ha1] at ha01
        rcases ha01 with h0 | h1
        · right; linear_combination -h0
        · left; linear_combination -h1
    · cases h
  · cases h

omit [Field F] [DecidableEq F] in
private theorem cliqueOf_mono_addClique (f : Facts F) (vs : List Var) (v : Var) (cid : Nat)
    (h : cid ∈ f.cliqueOf.getD v []) : cid ∈ (f.addClique vs).cliqueOf.getD v [] := by
  unfold Facts.addClique
  split
  · exact h
  · exact mem_insertCliqueVars_old f.nextClique vs f.cliqueOf v cid h

private theorem applyCliqueSubstForCid_sound {f : Facts F} {P N : List Var} {cid : Nat} {w : Var → F}
    (hf : FactsSound w f)
    (hndP : P.Nodup) (hndN : N.Nodup)
    (hbitsP : ∀ v ∈ P, w v = 0 ∨ w v = 1) (hbitsN : ∀ v ∈ N, w v = 0 ∨ w v = 1)
    (hPcid : ∀ p ∈ P, cid ∈ f.cliqueOf.getD p [])
    (hdiff : (P.map w).sum - (N.map w).sum = 0 ∨ (P.map w).sum - (N.map w).sum = 1)
    (hnoN10 : noRootFrom 1 N.length (0 : F) = true)
    (hnoN1m1 : noRootFrom 1 N.length (-1 : F) = true)
    (hnoN20 : noRootFrom 2 (N.length - 1) (0 : F) = true)
    (hnoN2m1 : noRootFrom 2 (N.length - 1) (-1 : F) = true)
    (hnoN21 : noRootFrom 2 (N.length - 1) (1 : F) = true) :
    FactsSound w (applyCliqueSubstForCid f P N cid) := by
  unfold applyCliqueSubstForCid
  dsimp only
  split
  · exact hf
  · have hP01 : (P.map w).sum = 0 ∨ (P.map w).sum = 1 :=
      sum_bool_of_pairwiseExcl hndP hbitsP fun x hx y hy hne =>
        hf.clique x y cid hne (hPcid x hx) (hPcid y hy)
    have hNclq : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → ¬ (w x = 1 ∧ w y = 1) := by
      intro x hx y hy hne ⟨hx1, hy1⟩
      rcases hP01 with hP0 | hP1 <;> rcases hdiff with hd0 | hd1
      · exact sum_ne_of_two_mem hndN hbitsN hnoN20 hx hy hne hx1 hy1 (by linear_combination hP0 - hd0)
      · exact sum_ne_of_two_mem hndN hbitsN hnoN2m1 hx hy hne hx1 hy1 (by linear_combination hP0 - hd1)
      · exact sum_ne_of_two_mem hndN hbitsN hnoN21 hx hy hne hx1 hy1 (by linear_combination hP1 - hd0)
      · exact sum_ne_of_two_mem hndN hbitsN hnoN20 hx hy hne hx1 hy1 (by linear_combination hP1 - hd1)
    let pSet := Std.HashSet.ofList P
    let restC := (f.cliqueMembers.getD cid []).filter fun v => !pSet.contains v
    have hrestCid : ∀ c ∈ restC, cid ∈ f.cliqueOf.getD c [] ∧ c ∉ P := by
      intro c hc
      obtain ⟨hcmem, hnotp⟩ := List.mem_filter.mp hc
      refine ⟨hf.cliqueMem cid c hcmem, fun hcP => ?_⟩
      simp only [Bool.not_eq_true'] at hnotp
      dsimp only [pSet] at hnotp
      rw [Std.HashSet.contains_ofList] at hnotp
      have := List.contains_iff_mem.mpr hcP
      rw [this] at hnotp
      cases hnotp
    have hNrest : ∀ n ∈ N, ∀ c ∈ restC, ¬ (w n = 1 ∧ w c = 1) := by
      intro n hn c hc ⟨hn1, hc1⟩
      obtain ⟨hccid, hcnotP⟩ := hrestCid c hc
      have hPzeros : ∀ p ∈ P, w p = 0 := by
        intro p hp
        have hpc : p ≠ c := fun heq => hcnotP (heq ▸ hp)
        rcases hbitsP p hp with hp0 | hp1
        · exact hp0
        · exact False.elim (hf.clique p c cid hpc (hPcid p hp) hccid ⟨hp1, hc1⟩)
      have hPsum0 : (P.map w).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact hPzeros p hp
      rcases hdiff with hd0 | hd1
      · exact sum_ne_of_one_mem hndN hbitsN hnoN10 hn hn1 (by linear_combination hPsum0 - hd0)
      · exact sum_ne_of_one_mem hndN hbitsN hnoN1m1 hn hn1 (by linear_combination hPsum0 - hd1)
    apply hf.addClique_sound
    intro x hx y hy hne ⟨hx1, hy1⟩
    rcases List.mem_append.mp hx with hxN | hxR <;>
      rcases List.mem_append.mp hy with hyN | hyR
    · exact hNclq x hxN y hyN hne ⟨hx1, hy1⟩
    · exact hNrest x hxN y hyR ⟨hx1, hy1⟩
    · exact hNrest y hyN x hxR ⟨hy1, hx1⟩
    · exact hf.clique x y cid hne (hrestCid x hxR).1 (hrestCid y hyR).1 ⟨hx1, hy1⟩

private theorem applyCliqueSubstList_sound {P N : List Var} {w : Var → F}
    (hndP : P.Nodup) (hndN : N.Nodup)
    (hbitsP : ∀ v ∈ P, w v = 0 ∨ w v = 1) (hbitsN : ∀ v ∈ N, w v = 0 ∨ w v = 1)
    (hdiff : (P.map w).sum - (N.map w).sum = 0 ∨ (P.map w).sum - (N.map w).sum = 1)
    (hnoN10 : noRootFrom 1 N.length (0 : F) = true)
    (hnoN1m1 : noRootFrom 1 N.length (-1 : F) = true)
    (hnoN20 : noRootFrom 2 (N.length - 1) (0 : F) = true)
    (hnoN2m1 : noRootFrom 2 (N.length - 1) (-1 : F) = true)
    (hnoN21 : noRootFrom 2 (N.length - 1) (1 : F) = true) :
    ∀ (cids : List Nat) (f : Facts F),
      FactsSound w f →
      (∀ cid ∈ cids, ∀ p ∈ P, cid ∈ f.cliqueOf.getD p []) →
      FactsSound w (applyCliqueSubstList f P N cids)
  | [], _, hf, _ => hf
  | cid :: rest, f, hf, hcids => by
      have hf1 := applyCliqueSubstForCid_sound hf hndP hndN hbitsP hbitsN
        (hcids cid (List.mem_cons_self ..)) hdiff hnoN10 hnoN1m1 hnoN20 hnoN2m1 hnoN21
      apply applyCliqueSubstList_sound hndP hndN hbitsP hbitsN hdiff
        hnoN10 hnoN1m1 hnoN20 hnoN2m1 hnoN21 rest _ hf1
      intro c hc p hp
      have hprev := hcids c (List.mem_cons_of_mem _ hc) p hp
      unfold applyCliqueSubstForCid
      dsimp only
      split
      · exact hprev
      · exact cliqueOf_mono_addClique f _ p c hprev

private theorem applyOneDirectSubst_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {a : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (ha01 : affineDenote w a = 0 ∨ affineDenote w a = 1) :
    FactsSound w (applyOneDirectSubst boolSet f a) := by
  unfold applyOneDirectSubst
  cases hd : diffBoolOf a with
  | none => exact hf
  | some pair =>
    rcases pair with ⟨P, N⟩
    obtain ⟨hndP, hndN, hdiff⟩ := diffBoolOf_sound hd ha01
    dsimp only
    by_cases hNe : N.isEmpty = true
    · rw [if_pos hNe]
      have hNnil : N = [] := List.isEmpty_iff.mp hNe
      rw [hNnil] at hdiff
      simp only [List.map_nil, List.sum_nil, sub_zero] at hdiff
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨⟨⟨⟨_, hbP⟩, hno0⟩, hno1⟩, _⟩ := hc
        have hbitsP : ∀ v ∈ P, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbP v hv)
        apply hf.addClique_sound
        intro x hx y hy hne ⟨hx1, hy1⟩
        rcases hdiff with h0 | h1
        · exact sum_ne_of_two_mem hndP hbitsP hno0 hx hy hne hx1 hy1 h0
        · exact sum_ne_of_two_mem hndP hbitsP hno1 hx hy hne hx1 hy1 h1
      · exact hf
    · rw [if_neg hNe]
      by_cases hPe : P.isEmpty = true
      · rw [if_pos hPe]; exact hf
      · rw [if_neg hPe]
        by_cases hcond : (P.all boolSet.contains && N.all boolSet.contains &&
            noRootFrom 1 N.length (0 : F) && noRootFrom 1 N.length (-1 : F)) = true
        · rw [if_pos hcond]
          simp only [Bool.and_eq_true, List.all_eq_true] at hcond
          obtain ⟨⟨⟨hbP, hbN⟩, hnoN10⟩, hnoN1m1⟩ := hcond
          have hbitsP : ∀ v ∈ P, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbP v hv)
          have hbitsN : ∀ v ∈ N, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbN v hv)
          let f1 :=
            if isKnownBoolSum boolSet f P then
              let fa := addParentImpls f N P true
              if N.length ≥ 2 && noRootFrom 2 (N.length - 1) (0 : F) &&
                  noRootFrom 2 (N.length - 1) (-1 : F) && noRootFrom 2 (N.length - 1) (1 : F) &&
                  !hasCommonClique fa N then
                fa.addClique N
              else fa
            else f
          have hf1 : FactsSound w f1 := by
            dsimp only [f1]
            by_cases hPbool : isKnownBoolSum boolSet f P = true
            · rw [if_pos hPbool]
              have hP01 := isKnownBoolSum_sound hndP hb hf hPbool
              let fa := addParentImpls f N P true
              have hfa : FactsSound w fa := by
                apply addParentImpls_sound hf
                intro _ n hn hn1
                rcases hP01 with hP0 | hP1
                · rcases hdiff with hd0 | hd1
                  · exact False.elim (sum_ne_of_one_mem hndN hbitsN hnoN10 hn hn1 (by linear_combination hP0 - hd0))
                  · exact False.elim (sum_ne_of_one_mem hndN hbitsN hnoN1m1 hn hn1 (by linear_combination hP0 - hd1))
                · exact hP1
              split
              · rename_i hcN
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcN
                obtain ⟨⟨⟨⟨_, hnoN20⟩, hnoN2m1⟩, hnoN21⟩, _⟩ := hcN
                apply hfa.addClique_sound
                intro x hx y hy hne ⟨hx1, hy1⟩
                rcases hP01 with hP0 | hP1 <;> rcases hdiff with hd0 | hd1
                · exact sum_ne_of_two_mem hndN hbitsN hnoN20 hx hy hne hx1 hy1 (by linear_combination hP0 - hd0)
                · exact sum_ne_of_two_mem hndN hbitsN hnoN2m1 hx hy hne hx1 hy1 (by linear_combination hP0 - hd1)
                · exact sum_ne_of_two_mem hndN hbitsN hnoN21 hx hy hne hx1 hy1 (by linear_combination hP1 - hd0)
                · exact sum_ne_of_two_mem hndN hbitsN hnoN20 hx hy hne hx1 hy1 (by linear_combination hP1 - hd1)
              · exact hfa
            · rw [if_neg hPbool]; exact hf
          by_cases hsub : (f1.nextClique < 1024 && noRootFrom 2 (N.length - 1) (0 : F) &&
              noRootFrom 2 (N.length - 1) (-1 : F) && noRootFrom 2 (N.length - 1) (1 : F)) = true
          · rw [if_pos hsub]
            simp only [Bool.and_eq_true] at hsub
            obtain ⟨⟨⟨_, hnoN20⟩, hnoN2m1⟩, hnoN21⟩ := hsub
            cases P with
            | nil => exact hf1
            | cons p0 restP =>
              apply applyCliqueSubstList_sound hndP hndN hbitsP hbitsN hdiff
                hnoN10 hnoN1m1 hnoN20 hnoN2m1 hnoN21 _ f1 hf1
              intro cid hcid p hp
              have hfilt := List.mem_filter.mp (List.mem_reverse.mp (List.mem_of_mem_take hcid))
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hfilt.1
              · obtain ⟨cid', hmem, hceq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hfilt.2) p hp')
                exact beq_iff_eq.mp hceq ▸ hmem
          · rw [if_neg hsub]; exact hf1
        · rw [if_neg hcond]; exact hf

private theorem collectDirectSubstFacts_sound {boolSet : Std.HashSet Var} {w : Var → F}
    (hb : BoolSound w boolSet) :
    ∀ (fuel : Nat) (f : Facts F),
      FactsSound w f → FactsSound w (collectDirectSubstFacts boolSet fuel f)
  | 0, _, hf => hf
  | fuel + 1, f, hf => by
      unfold collectDirectSubstFacts
      have hfold : ∀ (ds : List (List (Var × F) × F)) (acc : Facts F),
          FactsSound w acc →
          (∀ a ∈ ds, affineDenote w a = 0 ∨ affineDenote w a = 1) →
          FactsSound w (ds.foldl (applyOneDirectSubst boolSet) acc) := by
        intro ds
        induction ds with
        | nil => intro acc hacc _; exact hacc
        | cons a rest ih =>
            intro acc hacc hds
            exact ih _ (applyOneDirectSubst_sound hb hacc (hds a (List.mem_cons_self ..)))
              (fun x hx => hds x (List.mem_cons_of_mem _ hx))
      have hf' := hfold f.directList f hf hf.directList
      dsimp only
      split
      · exact collectDirectSubstFacts_sound hb fuel _ hf'
      · exact hf'

omit [DecidableEq F] in
theorem affine_filter_forced {forcedSet : Std.HashSet Var} {w : Var → F}
    (hf : ForcedSound w forcedSet) :
    ∀ ts : List (Var × F),
      ((ts.filter fun t => !forcedSet.contains t.1).map fun t => t.2 * w t.1).sum =
        (ts.map fun t => t.2 * w t.1).sum
  | [] => rfl
  | (v, k) :: rest => by
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hfv : forcedSet.contains v with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, affine_filter_forced hf rest,
          hf v hfv, mul_zero, zero_add]
      | false =>
        simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons,
          affine_filter_forced hf rest]

private theorem checkBuiltSignedCert_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {target : List (Var × F)} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : checkBuiltSignedCert boolSet f target = true) :
    (target.map fun t => t.2 * w t.1).sum = 0 ∨ (target.map fun t => t.2 * w t.1).sum = 1 := by
  unfold checkBuiltSignedCert at h
  cases hbuild : buildSignedCert boolSet f (target.map fun t => (t.1, t.2 == 1)) with
  | none => simp [hbuild] at h
  | some cert =>
    simp only [hbuild, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hchk, hnorm⟩ := h
    have hcden := (checkSignedCert_sound hb hf .none cert hchk).1
    have hsumEq : (target.map fun t => t.2 * w t.1).sum = SignedCert.denote w cert := by
      rw [← hnorm, normalizeTerms_sum, certCollect_sum]
      simp
    rw [hsumEq]; exact hcden

private theorem boolAffineCheckRaw_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {aff : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hok : boolAffineCheckRaw boolSet f aff = true) :
    affineDenote w aff = 0 ∨ affineDenote w aff = 1 := by
  rcases aff with ⟨terms, c⟩
  unfold boolAffineCheckRaw at hok
  dsimp only at hok
  split at hok
  · rename_i hdir
    exact checkDirectBool_sound hf hdir
  · have hdenLive : affineDenote w (terms, c) =
        affineDenote w (terms.filter (fun t => !f.forced.contains t.1), c) := by
      unfold affineDenote; rw [affine_filter_forced hf.forced terms]
    set live := terms.filter fun t => !f.forced.contains t.1
    split at hok
    · rename_i hempty
      have hnil : live = [] := List.isEmpty_iff.mp hempty
      rw [hdenLive, hnil]
      simp only [affineDenote, List.map_nil, List.sum_nil, zero_add]
      simp only [Bool.or_eq_true, beq_iff_eq] at hok
      exact hok
    · split at hok
      · rename_i hdirLive
        rw [hdenLive]; exact checkDirectBool_sound hf hdirLive
      · split at hok
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hcond
          obtain ⟨hc01, hlive⟩ := hcond
          set target := if c == 0 then live else negTerms live
          have htargetBits : ∀ v ∈ target.map Prod.fst, w v = 0 ∨ w v = 1 := by
            intro v hv
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
            dsimp only [target] at ht
            split at ht
            · exact hb t.1 (hlive t ht).2
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
              exact hb u.1 (hlive u hu).2
          have htargetVal :
              ((target.map fun t => t.2 * w t.1).sum = 0 ∨
                (target.map fun t => t.2 * w t.1).sum = 1) →
              affineDenote w (terms, c) = 0 ∨ affineDenote w (terms, c) = 1 := by
            intro ht01
            rw [hdenLive]; unfold affineDenote
            rcases hc01 with rfl | rfl
            · simp only [target, beq_self_eq_true, ↓reduceIte] at ht01
              simpa [add_zero] using ht01
            · have hne : ((1 : F) == 0) = false := by
                cases h : ((1 : F) == 0) with
                | false => rfl
                | true => exact False.elim (one_ne_zero (beq_iff_eq.mp h))
              simp only [target, hne, Bool.false_eq_true, ↓reduceIte, negTerms_sum] at ht01
              rcases ht01 with h0 | h1
              · right; linear_combination -h0
              · left; linear_combination -h1
          apply htargetVal
          split at hok
          · rename_i hcert
            exact checkBuiltSignedCert_sound hb hf hcert
          · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
            obtain ⟨hall1, hpairs⟩ := hok
            have hsum := sum_bool_of_allPairsExclFlex hf.excl hf.clique htargetBits hpairs
            have hrewAux : ∀ ls : List (Var × F), (∀ t ∈ ls, t.2 = 1) →
                (ls.map fun t => t.2 * w t.1).sum = ((ls.map Prod.fst).map w).sum := by
              intro ls
              induction ls with
              | nil => intro _; rfl
              | cons t tl ih =>
                  intro hls
                  have ht1 : t.2 = 1 := hls t (List.mem_cons_self ..)
                  simp [ht1, ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))]
            rw [hrewAux target hall1]
            exact hsum
        · cases hok

theorem boolAffineCheck_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {e : ArithExpr F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hok : boolAffineCheck boolSet f e = true) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  unfold boolAffineCheck at hok
  cases haff : affineOf e with
  | none => simp [haff] at hok
  | some aff =>
    simp only [haff] at hok
    rw [affineOf_denote w haff]
    exact boolAffineCheckRaw_sound hb hf hok

theorem dfsSteps_sound {e : ArithExpr F} {forced : Std.HashSet Var}
    {exclPairs : Std.HashSet (Var × Var)} {cliqueOf : Std.HashMap Var (List Nat)} {w : Var → F}
    (hf : ForcedSound w forced) (he : ExclSound w exclPairs) (hc : CliqueSound w cliqueOf) :
    ∀ (steps : List (Var × List (ArithExpr F))) (fixed assigned : List Var) (fuel : Nat),
      (dfsSteps e forced exclPairs cliqueOf assigned fuel steps).1 = true →
      (∀ u ∈ assigned, u ∈ fixed) →
      (∀ u ∈ fixed, w u = indicator assigned u) →
      (∀ v ∈ steps.map Prod.fst, w v = 0 ∨ w v = 1) →
      (∀ v ∈ steps.map Prod.fst, v ∉ fixed) →
      (steps.map Prod.fst).Nodup →
      (∀ i : Fin steps.length, ∀ c ∈ steps[i].2,
        c.denote w = 0 ∧
          ∀ u ∈ varsOf c, u ∈ (steps.take (i.1 + 1)).map Prod.fst ++ fixed) →
      (∀ u ∈ varsOf e, u ∈ steps.map Prod.fst ++ fixed) →
      e.denote w = 0 ∨ e.denote w = 1
  | [], fixed, assigned, fuel, hok, _, hagree, _, _, _, _, hevars => by
      simp only [dfsSteps, Bool.or_eq_true, decide_eq_true_eq] at hok
      have hcongr : e.denote w = e.denote (indicator assigned) :=
        denote_congr_vars e fun u hu => hagree u (by simpa using hevars u hu)
      rw [hcongr]
      exact hok
  | (v, ready) :: rest, fixed, assigned, fuel, hok, hassSub, hagree, hbits, hdisj, hnd, hready, hevars => by
      cases fuel with
      | zero => simp [dfsSteps] at hok
      | succ fuel' =>
        have hv_bits : w v = 0 ∨ w v = 1 := hbits v (List.mem_cons_self ..)
        have hv_nfixed : v ∉ fixed := hdisj v (List.mem_cons_self ..)
        have hv_nass : v ∉ assigned := fun h => hv_nfixed (hassSub v h)
        have hnd' := List.nodup_cons.mp hnd
        have hready0 : ∀ c ∈ ready, c.denote w = 0 ∧ ∀ u ∈ varsOf c, u ∈ v :: fixed := by
          intro c hc
          have h0 := hready ⟨0, by simp⟩ c hc
          simpa using h0
        have hreadyRest : ∀ i : Fin rest.length, ∀ c ∈ rest[i].2,
            c.denote w = 0 ∧ ∀ u ∈ varsOf c, u ∈ (rest.take (i.1 + 1)).map Prod.fst ++ (v :: fixed) := by
          intro i c hc
          have hi := hready ⟨i.1 + 1, by simp⟩ c hc
          refine ⟨hi.1, fun u hu => ?_⟩
          have hm := hi.2 u hu
          simp only [List.take_succ_cons, List.map_cons, List.cons_append, List.mem_cons,
            List.mem_append] at hm ⊢
          rcases hm with rfl | hm' | hm'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hm'
          · exact Or.inr (Or.inr hm')
        have hevars' : ∀ u ∈ varsOf e, u ∈ rest.map Prod.fst ++ (v :: fixed) := by
          intro u hu
          have hm := hevars u hu
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hm ⊢
          rcases hm with rfl | hm' | hm'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hm'
          · exact Or.inr (Or.inr hm')
        have hdisj' : ∀ u ∈ rest.map Prod.fst, u ∉ v :: fixed := by
          intro u hu hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hnd'.1 hu
          · exact hdisj u (List.mem_cons_of_mem _ hu) hmem'
        have hbits' : ∀ u ∈ rest.map Prod.fst, w u = 0 ∨ w u = 1 :=
          fun u hu => hbits u (List.mem_cons_of_mem _ hu)
        unfold dfsSteps at hok
        dsimp only at hok
        rcases hv_bits with hv0 | hv1
        · have hagree0 : ∀ u ∈ v :: fixed, w u = indicator assigned u := by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · simp [indicator, hv_nass, hv0]
            · exact hagree u hu'
          have hreadyTrue : (ready.all fun c => decide (c.denote (indicator assigned) = 0)) = true := by
            apply List.all_eq_true.mpr
            intro c hc
            have hce : c.denote w = c.denote (indicator assigned) :=
              denote_congr_vars c fun u hu => hagree0 u ((hready0 c hc).2 u hu)
            rw [decide_eq_true_eq, ← hce]
            exact (hready0 c hc).1
          simp only [hreadyTrue, ↓reduceIte] at hok
          cases hrec : dfsSteps e forced exclPairs cliqueOf assigned fuel' rest with
          | mk ok0 f1 =>
            simp only [hrec] at hok
            cases ok0 with
            | false => simp at hok
            | true =>
              exact dfsSteps_sound hf he hc rest (v :: fixed) assigned fuel'
                (by simp [hrec]) (fun u hu => List.mem_cons_of_mem _ (hassSub u hu))
                hagree0 hbits' hdisj' hnd'.2 hreadyRest hevars'
        · have hagree1 : ∀ u ∈ v :: fixed, w u = indicator (v :: assigned) u := by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · simp [indicator, hv1]
            · have huv : u ≠ v := fun heq => hv_nfixed (heq ▸ hu')
              have : (indicator (v :: assigned) u : F) = indicator assigned u := by
                simp [indicator, huv]
              rw [this]
              exact hagree u hu'
          have hreadyTrue1 : (ready.all fun c => decide (c.denote (indicator (v :: assigned)) = 0)) = true := by
            apply List.all_eq_true.mpr
            intro c hc
            have hce : c.denote w = c.denote (indicator (v :: assigned)) :=
              denote_congr_vars c fun u hu => hagree1 u ((hready0 c hc).2 u hu)
            rw [decide_eq_true_eq, ← hce]
            exact (hready0 c hc).1
          have hnotForced : forced.contains v = false := by
            cases hfc : forced.contains v with
            | false => rfl
            | true =>
              have : (1 : F) = 0 := hv1 ▸ hf v hfc
              exact False.elim (one_ne_zero this)
          have hnotExcl : assigned.any (fun u => pairExcl exclPairs cliqueOf u v) = false := by
            cases hxe : assigned.any (fun u => pairExcl exclPairs cliqueOf u v) with
            | false => rfl
            | true =>
              obtain ⟨u, hu, hex⟩ := List.any_eq_true.mp hxe
              have hu1 : w u = 1 := by
                rw [hagree u (hassSub u hu)]
                simp [indicator, hu]
              exact False.elim (pairExcl_sound he hc hex ⟨hu1, hv1⟩)
          cases hbranch0 : (if ready.all fun c => decide (c.denote (indicator assigned) = 0)
              then dfsSteps e forced exclPairs cliqueOf assigned fuel' rest else (true, fuel')) with
          | mk ok0 f1 =>
            simp only [hbranch0] at hok
            cases ok0 with
            | false => simp at hok
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotForced, hnotExcl,
                Bool.or_false, hreadyTrue1] at hok
              exact dfsSteps_sound hf he hc rest (v :: fixed) (v :: assigned) f1
                hok (fun u hu => by
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (hassSub u hu'))
                hagree1 hbits' hdisj' hnd'.2 hreadyRest hevars'

omit [Field F] [DecidableEq F] in
theorem bucketStepsAux_map_fst (fixed : List Var) :
    ∀ (cols : List Var) (remCs : List (ArithExpr F)),
      (bucketStepsAux fixed cols remCs).map Prod.fst = cols
  | [], _ => rfl
  | v :: vs, remCs => by
      simp [bucketStepsAux, bucketStepsAux_map_fst (v :: fixed) vs]

omit [DecidableEq F] in
theorem bucketStepsAux_ready {w : Var → F} :
    ∀ (cols : List Var) (fixed : List Var) (remCs : List (ArithExpr F)),
      (∀ c ∈ remCs, c.denote w = 0) →
      ∀ i : Fin (bucketStepsAux fixed cols remCs).length,
        ∀ c ∈ (bucketStepsAux fixed cols remCs)[i].2,
          c.denote w = 0 ∧
            ∀ u ∈ varsOf c,
              u ∈ ((bucketStepsAux fixed cols remCs).take (i.1 + 1)).map Prod.fst ++ fixed
  | [], _, _, _, i, _, _ => Fin.elim0 i
  | v :: vs, fixed, remCs, hrem, ⟨0, _⟩, c, hc => by
      simp only [bucketStepsAux, List.partition_eq_filter_filter, Fin.getElem_fin,
        List.getElem_cons_zero, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hc
      refine ⟨hrem c hc.1, fun u hu => ?_⟩
      simpa [bucketStepsAux] using hc.2 u hu
  | v :: vs, fixed, remCs, hrem, ⟨k + 1, hk⟩, c, hc => by
      simp only [bucketStepsAux, List.partition_eq_filter_filter, Fin.getElem_fin,
        List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right] at hk hc ⊢
      have hlater : ∀ d ∈ remCs.filter (not ∘ fun c => (varsOf c).all (· ∈ v :: fixed)), d.denote w = 0 :=
        fun d hd => hrem d (List.mem_filter.mp hd).1
      have ih := bucketStepsAux_ready vs (v :: fixed) _ hlater ⟨k, hk⟩ c hc
      refine ⟨ih.1, fun u hu => ?_⟩
      have hm := ih.2 u hu
      simp only [List.take_succ_cons, List.map_cons, List.cons_append, List.mem_cons,
        List.mem_append] at hm ⊢
      rcases hm with hm' | rfl | hm'
      · exact Or.inr (Or.inl hm')
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hm')

theorem runVerifiedDfs_sound {cs : List (ArithExpr F)}
    {boolSet : Std.HashSet Var} {f : Facts F}
    {e : ArithExpr F} {cols : List Var} {cIdxs : List Nat} {fuel : Nat} {w : Var → F}
    (sat : Scalar.Circuit.Satisfies cs w)
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hok : runVerifiedDfs cs.toArray boolSet f e cols cIdxs fuel = true) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  unfold runVerifiedDfs at hok
  dsimp only at hok
  split at hok
  · rename_i hcond
    simp only [Bool.and_eq_true, List.all_eq_true] at hcond
    obtain ⟨⟨hnd, hbool⟩, hesub⟩ := hcond
    set localCs := cIdxs.filterMap fun idx => cs.toArray[idx]?
    have hlocalSat : ∀ c ∈ localCs, c.denote w = 0 := by
      intro c hc
      obtain ⟨idx, _, hget⟩ := List.mem_filterMap.mp hc
      have hmem : c ∈ cs := by
        cases hlt : decide (idx < cs.toArray.size) with
        | false =>
          have hge : ¬ idx < cs.toArray.size := by simpa using hlt
          simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        | true =>
          have hlt' : idx < cs.toArray.size := of_decide_eq_true hlt
          rw [Array.getElem?_eq_getElem hlt', Option.some.injEq] at hget
          subst hget
          exact Array.getElem_mem_toList hlt'
      exact sat c hmem
    set steps := bucketStepsAux [] cols localCs
    have hfst : steps.map Prod.fst = cols := bucketStepsAux_map_fst [] cols localCs
    exact dfsSteps_sound hf.forced hf.excl hf.clique steps [] [] fuel hok
      (fun _ hu => by cases hu)
      (fun _ hu => by cases hu)
      (fun v hv => hb v (hbool v (hfst ▸ hv)))
      (fun _ _ hu => by cases hu)
      (hfst ▸ fastNodup_sound hnd)
      (bucketStepsAux_ready cols [] localCs hlocalSat)
      (fun u hu => by
        have h1 := hesub u hu
        rw [Std.HashSet.contains_ofList] at h1
        simp [hfst, List.contains_iff_mem.mp h1])
  · cases hok

theorem checkExprDfs_sound {cs : List (ArithExpr F)}
    {boolSet : Std.HashSet Var} {f : Facts F}
    {boolZeros : Array (Nat × List Var)} {varToZeros : Std.HashMap Var (List Nat)}
    {w : Var → F} {e : ArithExpr F} {expand : Bool} {fuel : Nat}
    (sat : Scalar.Circuit.Satisfies cs w)
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : checkExprDfs cs.toArray boolSet f boolZeros varToZeros e expand fuel = true) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  simp only [checkExprDfs] at h
  split at h
  · cases h
  · exact runVerifiedDfs_sound sat hb hf h

private theorem isConstOne_sound {e : ArithExpr F} (h : isConstOne e = true) (w : Var → F) :
    e.denote w = 1 := by
  cases e with
  | const k =>
    simp only [isConstOne, beq_iff_eq] at h
    simp [Scalar.Circuit.ArithExpr.denote, h]
  | var _ | add _ _ | sub _ _ | mul _ _ => simp [isConstOne] at h

theorem checkExprNoDfs_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) :
    ∀ {e : ArithExpr F}, checkExprNoDfs boolSet f e = true → e.denote w = 0 ∨ e.denote w = 1
  | .const k, h => by
      simp only [checkExprNoDfs, Bool.or_eq_true, beq_iff_eq] at h
      simpa [Scalar.Circuit.ArithExpr.denote] using h
  | .var v, h => by
      simp only [checkExprNoDfs, Bool.or_eq_true] at h
      simp only [Scalar.Circuit.ArithExpr.denote]
      rcases h with hforced | hbool
      · exact Or.inl (hf.forced v hforced)
      · exact hb v hbool
  | .mul x y, h => by
      simp only [checkExprNoDfs, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hx, hy⟩ | haff
      · have bx := checkExprNoDfs_sound hb hf hx
        have byy := checkExprNoDfs_sound hb hf hy
        simp only [Scalar.Circuit.ArithExpr.denote]
        rcases bx with bx | bx <;> rcases byy with byy | byy <;> simp [bx, byy]
      · exact boolAffineCheck_sound hb hf haff
  | .sub x y, h => by
      simp only [checkExprNoDfs, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hx, hy⟩ | haff
      · have one := isConstOne_sound hx w
        have byy := checkExprNoDfs_sound hb hf hy
        simp only [Scalar.Circuit.ArithExpr.denote, one]
        rcases byy with byy | byy <;> simp [byy]
      · exact boolAffineCheck_sound hb hf haff
  | .add x y, h => boolAffineCheck_sound hb hf h

theorem checkExprFallback_sound {cs : List (ArithExpr F)}
    {boolSet : Std.HashSet Var} {f : Facts F}
    {boolZeros : Array (Nat × List Var)} {varToZeros : Std.HashMap Var (List Nat)}
    {w : Var → F} {e : ArithExpr F}
    (sat : Scalar.Circuit.Satisfies cs w)
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : checkExprFallback cs cs.toArray boolSet f boolZeros varToZeros e = true) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  unfold checkExprFallback at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((haff | h1) | h2) | hdir
  · exact boolAffineCheck_sound hb hf haff
  · exact checkExprDfs_sound sat hb hf h1
  · exact checkExprDfs_sound sat hb hf h2
  · exact boolDirect_sound hdir sat

theorem checkExprFast_sound {cs : List (ArithExpr F)}
    {boolSet : Std.HashSet Var} {f : Facts F}
    {boolZeros : Array (Nat × List Var)} {varToZeros : Std.HashMap Var (List Nat)}
    {w : Var → F}
    (sat : Scalar.Circuit.Satisfies cs w)
    (hb : BoolSound w boolSet) (hf : FactsSound w f) :
    ∀ {e : ArithExpr F},
      checkExprFast cs cs.toArray boolSet f boolZeros varToZeros e = true →
      e.denote w = 0 ∨ e.denote w = 1
  | .const k, h => by
      simp only [checkExprFast, Bool.or_eq_true, beq_iff_eq] at h
      simpa [Scalar.Circuit.ArithExpr.denote] using h
  | .var v, h => by
      simp only [checkExprFast, Bool.or_eq_true] at h
      simp only [Scalar.Circuit.ArithExpr.denote]
      rcases h with hforced | hbool
      · exact Or.inl (hf.forced v hforced)
      · exact hb v hbool
  | .mul x y, h => by
      simp only [checkExprFast, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hx, hy⟩ | hfb
      · have bx := checkExprFast_sound sat hb hf hx
        have byy := checkExprFast_sound sat hb hf hy
        simp only [Scalar.Circuit.ArithExpr.denote]
        rcases bx with bx | bx <;> rcases byy with byy | byy <;> simp [bx, byy]
      · exact checkExprFallback_sound sat hb hf hfb
  | .sub x y, h => by
      simp only [checkExprFast, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hx, hy⟩ | hfb
      · have one : x.denote w = 1 := by
          rcases hx with h1 | hpoly
          · exact isConstOne_sound h1 w
          · have hp := Poly.Identical.denote w hpoly
            rw [Poly.denote_ofExpr] at hp
            simp only [Poly.denote, Poly.const, Mono.eval, List.map_cons, List.map_nil,
              List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero] at hp
            exact hp
        have byy := checkExprFast_sound sat hb hf hy
        simp only [Scalar.Circuit.ArithExpr.denote, one]
        rcases byy with byy | byy <;> simp [byy]
      · exact checkExprFallback_sound sat hb hf hfb
  | .add x y, h => checkExprFallback_sound sat hb hf h

omit [Field F] in
private theorem mem_fastDedupExprAux :
    ∀ (xs : List (ArithExpr F)) (seen : Std.HashMap UInt64 (List (ArithExpr F)))
      (acc : List (ArithExpr F)),
      (∀ k y, y ∈ seen.getD k [] → y ∈ acc) →
      ∀ z, (z ∈ acc ∨ z ∈ xs) → z ∈ fastDedupExprAux seen acc xs
  | [], _, _, _, _, hz => hz.elim id (fun h => by cases h)
  | x :: rest, seen, acc, hinv, z, hz => by
      unfold fastDedupExprAux
      dsimp only
      by_cases hcont : ((seen.getD (exprHash x) []).any (fun y => decide (y = x))) = true
      · rw [if_pos hcont]
        obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hcont
        have hxacc : x ∈ acc := (of_decide_eq_true hxy) ▸ hinv (exprHash x) y hy
        apply mem_fastDedupExprAux rest seen acc hinv z
        rcases hz with hza | hzx
        · exact Or.inl hza
        · rcases List.mem_cons.mp hzx with rfl | hzr
          · exact Or.inl hxacc
          · exact Or.inr hzr
      · rw [if_neg hcont]
        have hinv' : ∀ k y,
            y ∈ (seen.insert (exprHash x) (x :: seen.getD (exprHash x) [])).getD k [] →
            y ∈ x :: acc := by
          intro k y hy
          rw [Std.HashMap.getD_insert] at hy
          by_cases hk : (exprHash x == k) = true
          · rw [if_pos hk] at hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hinv (exprHash x) y hy')
          · rw [if_neg hk] at hy
            exact List.mem_cons_of_mem _ (hinv k y hy)
        apply mem_fastDedupExprAux rest _ (x :: acc) hinv' z
        rcases hz with hza | hzx
        · exact Or.inl (List.mem_cons_of_mem _ hza)
        · rcases List.mem_cons.mp hzx with rfl | hzr
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr hzr

omit [Field F] in
private theorem mem_fastDedupExpr {xs : List (ArithExpr F)} {z : ArithExpr F}
    (hz : z ∈ xs) : z ∈ fastDedupExpr xs :=
  mem_fastDedupExprAux xs {} [] (fun _ _ h => by simp at h) z (Or.inr hz)

private theorem substCompositeAff_denote (w' : Var → F) (vid piv : Var) (pivCoeff : F)
    (A aff : List (Var × F) × F) (hvid : w' vid = affineDenote w' A) :
    affineDenote w' (substCompositeAff vid piv pivCoeff A aff) = affineDenote w' aff := by
  unfold substCompositeAff
  cases findCoeff piv aff.1 with
  | none => rfl
  | some b =>
    dsimp only
    rw [addAff_denote, addAff_denote, scaleAffine_denote]
    have hterm : affineDenote w' ([(vid, b * pivCoeff⁻¹)], (0 : F)) =
        (b * pivCoeff⁻¹) * affineDenote w' A := by
      simp [affineDenote, hvid]
    rw [hterm]
    ring

private theorem affineDenote_update_ne (w : Var → F) (vid : Var) (val : F) :
    ∀ (a : List (Var × F) × F), affFresh vid a = true →
      affineDenote (fun v => if v = vid then val else w v) a = affineDenote w a := by
  intro ⟨ts, c⟩ h
  unfold affineDenote
  unfold affFresh at h
  dsimp only at h ⊢
  congr 1
  induction ts with
  | nil => rfl
  | cons hd rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    simp only [List.map_cons, List.sum_cons]
    rw [if_neg h.1, ih h.2]

private theorem boolSound_update_insert {w : Var → F} {S : Std.HashSet Var} {vid : Var} {val : F}
    (hb : BoolSound w S) (hval : val = 0 ∨ val = 1) :
    BoolSound (fun v => if v = vid then val else w v) (S.insert vid) := by
  intro u hu
  by_cases huv : u = vid
  · subst huv; simp [hval]
  · dsimp only
    rw [if_neg huv]
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
    rcases hu with hEq | hIn
    · subst hEq; exact absurd rfl huv
    · exact hb u hIn

private theorem buildDirectBoolMap_sound {w : Var → F} {dbl : List (List (Var × F) × F)}
    (hdbl : ∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) :
    DirectBoolSound w (buildDirectBoolMap dbl) := by
  unfold buildDirectBoolMap
  suffices ∀ (ds : List (List (Var × F) × F)) (acc : Std.HashMap UInt64 (List (List (Var × F) × F))),
      DirectBoolSound w acc → (∀ a ∈ ds, affineDenote w a = 0 ∨ affineDenote w a = 1) →
      DirectBoolSound w (ds.foldl insertDirectBoolMap acc) by
    exact this dbl {} (fun _ _ h => by simp at h) hdbl
  intro ds
  induction ds with
  | nil => intro acc hacc _; exact hacc
  | cons a rest ih =>
    intro acc hacc ha
    exact ih _ (directBoolSound_insert hacc (ha a (List.mem_cons_self ..)))
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))

private structure VirtStateSound (wOrig w : Var → F) (st : VirtState F) : Prop where
  bool : BoolSound w (VirtState.boolSet st)
  dblOk : ∀ a ∈ VirtState.dbl st, affineDenote w a = 0 ∨ affineDenote w a = 1
  linOk : ∀ a ∈ VirtState.linAffs st, affineDenote w a = 0
  mulOk : ∀ p ∈ VirtState.mulAffs st, affineDenote w p.1 * affineDenote w p.2 = 0
  remOk : ∀ e a, (e, some a) ∈ VirtState.remItems st → e.denote wOrig = affineDenote w a

private theorem selectCompositeAux_mem (boolSet : Std.HashSet Var) :
    ∀ (dbl : List (List (Var × F) × F)) (best : Option ((List (Var × F) × F) × Var × F × Nat))
      {res : (List (Var × F) × F) × Var × F × Nat},
      selectCompositeAux boolSet dbl best = some res →
      (best = some res ∨ res.1 ∈ dbl) := by
  intro dbl
  induction dbl with
  | nil => intro best res h; exact Or.inl h
  | cons a rest ih =>
    intro best res h
    unfold selectCompositeAux at h
    rcases ih _ h with hbest' | hrest
    · cases hp : findNonBoolPivot boolSet a.1 with
      | none =>
        simp only [hp] at hbest'
        exact Or.inl hbest'
      | some p =>
        rcases p with ⟨piv, pivCoeff⟩
        simp only [hp] at hbest'
        cases best with
        | none =>
          simp only [Option.some.injEq] at hbest'
          subst hbest'
          exact Or.inr (List.mem_cons_self ..)
        | some b =>
          dsimp only at hbest'
          by_cases hsc : a.1.length * 2 + (if a.2 == 0 then 0 else 1) < b.2.2.2
          · simp only [hsc, ↓reduceIte, Option.some.injEq] at hbest'
            subst hbest'
            exact Or.inr (List.mem_cons_self ..)
          · simp only [hsc, ↓reduceIte] at hbest'
            exact Or.inl hbest'
    · exact Or.inr (List.mem_cons_of_mem _ hrest)

private theorem selectComposite_mem {boolSet : Std.HashSet Var} {dbl : List (List (Var × F) × F)}
    {a : List (Var × F) × F} {piv : Var} {k : F}
    (h : selectComposite boolSet dbl = some (a, piv, k)) : a ∈ dbl := by
  unfold selectComposite at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨a', piv', k', _⟩, haux, heq⟩
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, _, _⟩ := heq
  rcases selectCompositeAux_mem boolSet dbl none haux with hnone | hmem
  · cases hnone
  · exact hmem

private theorem applyCompositeLift_sound {wOrig w : Var → F} {st : VirtState F}
    {vid piv : Var} {pivCoeff : F} {A : List (Var × F) × F}
    (hst : VirtStateSound wOrig w st) (hA : A ∈ VirtState.dbl st)
    (hFreshA : affFresh vid A = true) (hFreshSt : virtStateFresh vid st = true) :
    ∃ w', VirtStateSound wOrig w' (applyCompositeLift vid piv pivCoeff A st) := by
  let w' : Var → F := fun v => if v = vid then affineDenote w A else w v
  have hA01 : affineDenote w A = 0 ∨ affineDenote w A = 1 := hst.dblOk A hA
  have hvid : w' vid = affineDenote w' A := by
    change (if vid = vid then affineDenote w A else w vid) = affineDenote w' A
    rw [if_pos rfl, affineDenote_update_ne w vid (affineDenote w A) A hFreshA]
  unfold virtStateFresh at hFreshSt
  simp only [Bool.and_eq_true, List.all_eq_true] at hFreshSt
  obtain ⟨⟨⟨hfDbl, hfLin⟩, hfMul⟩, hfRem⟩ := hFreshSt
  refine ⟨w', ?_⟩
  refine {
    bool := boolSound_update_insert hst.bool hA01
    dblOk := ?_
    linOk := ?_
    mulOk := ?_
    remOk := ?_
  }
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    rw [substCompositeAff_denote w' vid piv pivCoeff A a hvid,
      affineDenote_update_ne w vid (affineDenote w A) a (hfDbl a ha)]
    exact hst.dblOk a ha
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    rw [substCompositeAff_denote w' vid piv pivCoeff A a hvid,
      affineDenote_update_ne w vid (affineDenote w A) a (hfLin a ha)]
    exact hst.linOk a ha
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    have hfp := hfMul p hp
    rw [substCompositeAff_denote w' vid piv pivCoeff A p.1 hvid,
      substCompositeAff_denote w' vid piv pivCoeff A p.2 hvid,
      affineDenote_update_ne w vid (affineDenote w A) p.1 hfp.1,
      affineDenote_update_ne w vid (affineDenote w A) p.2 hfp.2]
    exact hst.mulOk p hp
  · intro e a' ha'
    obtain ⟨⟨e0, oa⟩, hp, heq⟩ := List.mem_map.mp ha'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, hmap⟩ := heq
    cases oa with
    | none => simp at hmap
    | some a =>
      simp only [Option.map_some, Option.some.injEq] at hmap
      subst hmap
      have hfa : affFresh vid a = true := by simpa using hfRem (e0, some a) hp
      rw [substCompositeAff_denote w' vid piv pivCoeff A a hvid,
        affineDenote_update_ne w vid (affineDenote w A) a hfa]
      exact hst.remOk e0 a hp

private theorem liftComposites_sound {wOrig : Var → F} :
    ∀ (fuel : Nat) (st : VirtState F) {w : Var → F},
      VirtStateSound wOrig w st →
      ∃ w', VirtStateSound wOrig w' (liftComposites fuel st)
  | 0, _, w, hst => ⟨w, hst⟩
  | fuel + 1, st, w, hst => by
    unfold liftComposites
    cases hsel : selectComposite (VirtState.boolSet st) (VirtState.dbl st) with
    | none => exact ⟨w, hst⟩
    | some triple =>
      rcases triple with ⟨A, piv, pivCoeff⟩
      simp only
      split
      · rename_i hfr
        simp only [Bool.and_eq_true] at hfr
        obtain ⟨w', hst'⟩ := applyCompositeLift_sound hst (selectComposite_mem hsel) hfr.1 hfr.2
        exact liftComposites_sound fuel _ hst'
      · exact ⟨w, hst⟩

private theorem liftComposites_remItems_fst :
    ∀ (fuel : Nat) (st : VirtState F),
      (VirtState.remItems (liftComposites fuel st)).map Prod.fst = (VirtState.remItems st).map Prod.fst
  | 0, _ => rfl
  | fuel + 1, st => by
    unfold liftComposites
    cases selectComposite (VirtState.boolSet st) (VirtState.dbl st) with
    | none => rfl
    | some triple =>
      rcases triple with ⟨A, piv, pivCoeff⟩
      simp only
      split
      · rw [liftComposites_remItems_fst fuel]
        simp [applyCompositeLift, List.map_map, Function.comp_def]
      · rfl

private theorem checkVirtualComposite_sound {pre : PreResult F} {remaining : List (ArithExpr F)}
    {w : Var → F} (hpre : PreResultSound w pre)
    {e : ArithExpr F} (he : e ∈ remaining) (hnot : e ∉ checkVirtualComposite pre remaining) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  unfold checkVirtualComposite at hnot
  cases hsel : selectComposite (PreResult.boolSet pre) (PreResult.directList pre) with
  | none =>
    simp only [hsel] at hnot
    exact absurd he hnot
  | some _ =>
    simp only [hsel] at hnot
    let st0 : VirtState F :=
      VirtState.mk (PreResult.boolSet pre) (PreResult.directList pre)
        (PreResult.linAffs pre) (PreResult.mulAffs pre)
        (remaining.map fun x => (x, affineOf x))
    have hst0 : VirtStateSound w w st0 := {
      bool := hpre.bool
      dblOk := hpre.directList
      linOk := hpre.linOk
      mulOk := hpre.mulOk
      remOk := fun x a hx => by
        obtain ⟨y, _, hy⟩ := List.mem_map.mp hx
        simp only [Prod.mk.injEq] at hy
        obtain ⟨rfl, haff⟩ := hy
        exact affineOf_denote w haff
    }
    obtain ⟨w', hstFin⟩ := liftComposites_sound 16 st0 hst0
    set stFin := liftComposites 16 st0
    have hmemFst : e ∈ (VirtState.remItems stFin).map Prod.fst := by
      rw [liftComposites_remItems_fst 16 st0]
      simpa [st0] using he
    obtain ⟨⟨e0, oa⟩, hp, rfl⟩ := List.mem_map.mp hmemFst
    let dbV := buildDirectBoolMap (VirtState.dbl stFin)
    let preV : PreResult F :=
      PreResult.mk (VirtState.boolSet stFin) dbV (VirtState.dbl stFin) []
        (VirtState.linAffs stFin) (VirtState.mulAffs stFin)
    have hpreV : PreResultSound w' preV := {
      bool := hstFin.bool
      direct := buildDirectBoolMap_sound hstFin.dblOk
      directList := hstFin.dblOk
      casc := fun _ hc => by cases hc
      linOk := hstFin.linOk
      mulOk := hstFin.mulOk
    }
    let edgesV := allOrientedEdges (PreResult.mulAffs preV)
    let edgeMapV := buildPrefixEdgeMap edgesV
    have hedgesV := allOrientedEdges_sound hpreV.mulOk
    have hedgeMapV := buildPrefixEdgeMap_sound hedgesV
    have hpreV2 := refineBoolWithPrefixChains_sound hedgeMapV hedgesV 3 preV hpreV
    let preV2 := refineBoolWithPrefixChains edgeMapV edgesV 3 preV
    have hbV : BoolSound w' (PreResult.boolSet preV2) := hpreV2.bool
    have hf1a := collectFactsFromPre_sound hbV hpreV2.direct hpreV2.directList hpreV2.linOk hpreV2.mulOk
    have hf1b := collectDirectSubstFacts_sound hbV 2 _ hf1a
    have hf2 := collectPrefixChainFacts_sound hbV hf1b hedgeMapV hedgesV
    have hf3 := collectMixedFacts_sound hbV hf2 hpreV2.mulOk
    have hfV := closeForcedZeros_sound hbV 32 _
      (closeMultiImplToParents_sound hbV 32 _ (collectDirectSubstFacts_sound hbV 12 _ hf3))
    let factsV := closeForcedZeros (PreResult.boolSet preV2) 32
      (closeMultiImplToParents (PreResult.boolSet preV2) 32
        (collectDirectSubstFacts (PreResult.boolSet preV2) 12
          (collectMixedFacts (PreResult.boolSet preV2)
            (collectPrefixChainFacts (PreResult.boolSet preV2)
              (collectDirectSubstFacts (PreResult.boolSet preV2) 2
                (collectFactsFromPre (PreResult.boolSet preV2) (PreResult.directBool preV2)
                  (PreResult.directList preV2) (PreResult.linAffs preV2) (PreResult.mulAffs preV2)))
              edgeMapV edgesV)
            (PreResult.mulAffs preV2))))
    cases oa with
    | none =>
      exfalso
      apply hnot
      exact List.mem_filterMap.mpr ⟨(e0, none), hp, rfl⟩
    | some aff' =>
      cases hchk : boolAffineCheckRaw (PreResult.boolSet preV2) factsV aff' with
      | false =>
        exfalso
        apply hnot
        have hfm : (match (e0, some aff').2 with
            | some a => if boolAffineCheckRaw (PreResult.boolSet preV2) factsV a then none else some (e0, some aff').1
            | none => some (e0, some aff').1) = some e0 := by
          dsimp only
          rw [hchk]
          rfl
        exact List.mem_filterMap.mpr ⟨(e0, some aff'), hp, hfm⟩
      | true =>
        rw [hstFin.remOk e0 aff' hp]
        exact boolAffineCheckRaw_sound hbV hfV hchk

theorem checkChipEnables_unactivated_sound {c : Chip F}
    (ok : checkChipEnables c = true) {w : Var → F}
    (sat : Scalar.Circuit.Satisfies c.constraints w) :
    (∀ s ∈ c.sends, s.enable.denote w = 0 ∨ s.enable.denote w = 1) ∧
      ∀ m ∈ c.memory, m.enable.denote w = 0 ∨ m.enable.denote w = 1 := by
  simp only [checkChipEnables] at ok
  set enables := fastDedupExpr (c.sends.map (·.enable) ++ c.memory.map (·.enable))
  have hmemS : ∀ s ∈ c.sends, s.enable ∈ enables := fun s hs =>
    mem_fastDedupExpr (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  have hmemM : ∀ m ∈ c.memory, m.enable ∈ enables := fun m hm =>
    mem_fastDedupExpr (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
  split at ok
  · rename_i hempty
    have hnil : enables = [] := List.isEmpty_iff.mp hempty
    refine ⟨fun s hs => by have := hmemS s hs; simp [hnil] at this,
      fun m hm => by have := hmemM m hm; simp [hnil] at this⟩
  · have hpre0 := collectBoolAndPre_sound sat
    set pre0 := collectBoolAndPre c.constraints
    have hb0 : BoolSound w (PreResult.boolSet pre0) := hpre0.bool
    have hf0 := collectFactsFromPre_sound hb0 hpre0.direct hpre0.directList hpre0.linOk hpre0.mulOk
    set facts0 := collectFactsFromPre (PreResult.boolSet pre0) (PreResult.directBool pre0)
      (PreResult.directList pre0) (PreResult.linAffs pre0) (PreResult.mulAffs pre0)
    set rem0 := enables.filter fun e => !checkExprNoDfs (PreResult.boolSet pre0) facts0 e
    have lift0 : (∀ e ∈ rem0, e.denote w = 0 ∨ e.denote w = 1) →
        (∀ s ∈ c.sends, s.enable.denote w = 0 ∨ s.enable.denote w = 1) ∧
          ∀ m ∈ c.memory, m.enable.denote w = 0 ∨ m.enable.denote w = 1 := by
      intro hrem0
      have hcert : ∀ e ∈ enables, e.denote w = 0 ∨ e.denote w = 1 := by
        intro e he
        cases hno : checkExprNoDfs (PreResult.boolSet pre0) facts0 e with
        | true => exact checkExprNoDfs_sound hb0 hf0 hno
        | false => exact hrem0 e (List.mem_filter.mpr ⟨he, by simp [hno]⟩)
      exact ⟨fun s hs => hcert s.enable (hmemS s hs), fun m hm => hcert m.enable (hmemM m hm)⟩
    split at ok
    · rename_i hrem0Empty
      have hnil : rem0 = [] := List.isEmpty_iff.mp hrem0Empty
      exact lift0 (fun e he => by simp [hnil] at he)
    · have hf0b := collectDirectSubstFacts_sound hb0 2 _
        (collectMixedFacts_sound hb0 hf0 hpre0.mulOk)
      set facts0b := collectDirectSubstFacts (PreResult.boolSet pre0) 2
        (collectMixedFacts (PreResult.boolSet pre0) facts0 (PreResult.mulAffs pre0))
      set rem0b := rem0.filter fun e => !checkExprNoDfs (PreResult.boolSet pre0) facts0b e
      have lift0b : (∀ e ∈ rem0b, e.denote w = 0 ∨ e.denote w = 1) →
          ∀ e ∈ rem0, e.denote w = 0 ∨ e.denote w = 1 := by
        intro hrem0b e he
        cases hno : checkExprNoDfs (PreResult.boolSet pre0) facts0b e with
        | true => exact checkExprNoDfs_sound hb0 hf0b hno
        | false => exact hrem0b e (List.mem_filter.mpr ⟨he, by simp [hno]⟩)
      split at ok
      · rename_i hrem0bEmpty
        have hnil : rem0b = [] := List.isEmpty_iff.mp hrem0bEmpty
        exact lift0 (lift0b (fun e he => by simp [hnil] at he))
      · set edges := allOrientedEdges (PreResult.mulAffs pre0)
        set edgeMap := buildPrefixEdgeMap edges
        have hedges := allOrientedEdges_sound hpre0.mulOk
        have hedgeMap := buildPrefixEdgeMap_sound hedges
        have hpre := refineBoolWithPrefixChains_sound hedgeMap hedges 3 pre0 hpre0
        set pre := refineBoolWithPrefixChains edgeMap edges 3 pre0
        have hb : BoolSound w (PreResult.boolSet pre) := hpre.bool
        have hf1a := collectFactsFromPre_sound hb hpre.direct hpre.directList hpre.linOk hpre.mulOk
        have hf1b := collectDirectSubstFacts_sound hb 2 _ hf1a
        have hf2 := collectPrefixChainFacts_sound hb hf1b hedgeMap hedges
        have hf3 := collectMixedFacts_sound hb hf2 hpre.mulOk
        have hf := closeForcedZeros_sound hb 32 _
          (closeMultiImplToParents_sound hb 32 _ (collectDirectSubstFacts_sound hb 12 _ hf3))
        set facts := closeForcedZeros (PreResult.boolSet pre) 32
          (closeMultiImplToParents (PreResult.boolSet pre) 32
            (collectDirectSubstFacts (PreResult.boolSet pre) 12
              (collectMixedFacts (PreResult.boolSet pre)
                (collectPrefixChainFacts (PreResult.boolSet pre)
                  (collectDirectSubstFacts (PreResult.boolSet pre) 2
                    (collectFactsFromPre (PreResult.boolSet pre) (PreResult.directBool pre)
                      (PreResult.directList pre) (PreResult.linAffs pre) (PreResult.mulAffs pre)))
                  edgeMap edges)
                (PreResult.mulAffs pre))))
        set remaining := rem0b.filter fun e => !checkExprNoDfs (PreResult.boolSet pre) facts e
        apply lift0
        apply lift0b
        intro e he
        cases hno : checkExprNoDfs (PreResult.boolSet pre) facts e with
        | true => exact checkExprNoDfs_sound hb hf hno
        | false =>
          have herem : e ∈ remaining := List.mem_filter.mpr ⟨he, by simp [hno]⟩
          set focusVars := remaining.flatMap fastVarsDedup
          have hfExcl := closeMultiImplExcl_sound hb focusVars 16 _
            (collectDirectSubstFacts_sound hb 8 _
              (closeMultiImplExcl_sound hb focusVars 16 _ hf))
          set factsExcl := closeMultiImplExcl (PreResult.boolSet pre) focusVars 16
            (collectDirectSubstFacts (PreResult.boolSet pre) 8
              (closeMultiImplExcl (PreResult.boolSet pre) focusVars 16 facts))
          set remExcl := remaining.filter fun x => !checkExprNoDfs (PreResult.boolSet pre) factsExcl x
          cases hno2 : checkExprNoDfs (PreResult.boolSet pre) factsExcl e with
          | true => exact checkExprNoDfs_sound hb hfExcl hno2
          | false =>
            have heremExcl : e ∈ remExcl := List.mem_filter.mpr ⟨herem, by simp [hno2]⟩
            set remVirt := checkVirtualComposite pre remExcl
            by_cases hrv : e ∈ remVirt
            · split at ok
              · rename_i hremEmpty
                have hnil : remaining = [] := List.isEmpty_iff.mp hremEmpty
                simp [hnil] at herem
              · split at ok
                · rename_i hreEmpty
                  have hnil : remExcl = [] := List.isEmpty_iff.mp hreEmpty
                  simp [hnil] at heremExcl
                · split at ok
                  · rename_i hrvEmpty
                    have hnil : remVirt = [] := List.isEmpty_iff.mp hrvEmpty
                    simp [hnil] at hrv
                  · exact checkExprFast_sound sat hb hfExcl ((List.all_eq_true.mp ok) e hrv)
            · exact checkVirtualComposite_sound hpre heremExcl hrv

/-- `checkChipEnables` discharges `Boolean` on every row satisfying the activated
chip's constraints, with no `SmallCast` side condition. -/
theorem boolean_of_checkChipEnables {c : Chip F}
    (ok : checkChipEnables c = true) {w : Var → F}
    (sat : Scalar.Circuit.Satisfies (Activation.compile c).constraints w) : Boolean c w := by
  have hsel : w c.numVars = 0 ∨ w c.numVars = 1 := by
    have h := sat (Activation.boolean c.numVars) (by simp [Activation.compile])
    simpa [Activation.boolean, Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] using h
  rcases hsel with h0 | h1
  · constructor
    · intro s hs
      obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
      have hguard : (Activation.send c.numVars s0).enable ∈ Activation.guards c :=
        List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨s0, hs0, rfl⟩))
      have hsil := sat (Activation.silent c.numVars (Activation.send c.numVars s0).enable)
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hguard, rfl⟩)))
      simp only [Activation.silent, Polynomial.denote_simplify, Scalar.Circuit.ArithExpr.denote,
        h0, sub_zero, one_mul] at hsil
      exact Or.inl hsil
    · intro m hm
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      have hguard : (Activation.memory c.numVars m0).enable ∈ Activation.guards c :=
        List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨m0, hm0, rfl⟩))
      have hsil := sat (Activation.silent c.numVars (Activation.memory c.numVars m0).enable)
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hguard, rfl⟩)))
      simp only [Activation.silent, Polynomial.denote_simplify, Scalar.Circuit.ArithExpr.denote,
        h0, sub_zero, one_mul] at hsil
      exact Or.inl hsil
  · have hsat0 : Scalar.Circuit.Satisfies c.constraints w := by
      intro p hp
      have hp' := sat (Activation.polynomial c.numVars p)
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      simpa [Activation.polynomial_active c.numVars p w h1] using hp'
    obtain ⟨hS, hM⟩ := checkChipEnables_unactivated_sound ok hsat0
    constructor
    · intro s hs
      obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
      simpa [Activation.send, Activation.polynomial_active c.numVars s0.enable w h1] using hS s0 hs0
    · intro m hm
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      simpa [Activation.memory, Activation.polynomial_active c.numVars m0.enable w h1] using hM m0 hm0

omit [Field F] in
private theorem mem_of_mem_fastDedupExprAux :
    ∀ (xs : List (ArithExpr F)) (seen : Std.HashMap UInt64 (List (ArithExpr F)))
      (acc : List (ArithExpr F)) (z : ArithExpr F),
      z ∈ fastDedupExprAux seen acc xs → z ∈ acc ∨ z ∈ xs
  | [], _, _, _, hz => Or.inl hz
  | x :: rest, seen, acc, z, hz => by
      unfold fastDedupExprAux at hz
      dsimp only at hz
      split_ifs at hz
      · rcases mem_of_mem_fastDedupExprAux rest seen acc z hz with hza | hzr
        · exact Or.inl hza
        · exact Or.inr (List.mem_cons_of_mem _ hzr)
      · rcases mem_of_mem_fastDedupExprAux rest _ (x :: acc) z hz with hza | hzr
        · rcases List.mem_cons.mp hza with rfl | hza'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hza'
        · exact Or.inr (List.mem_cons_of_mem _ hzr)

/-- Any chip whose send and memory enables are all constant `0` or `1` passes
`checkChipEnables` without requiring kernel reduction of `Std.HashMap`. -/
theorem checkChipEnables_of_const_enables {c : Chip F}
    (hs : ∀ s ∈ c.sends, s.enable = .const 0 ∨ s.enable = .const 1)
    (hm : ∀ m ∈ c.memory, m.enable = .const 0 ∨ m.enable = .const 1) :
    checkChipEnables c = true := by
  unfold checkChipEnables
  dsimp only
  by_cases h1 : (fastDedupExpr (c.sends.map (·.enable) ++ c.memory.map (·.enable))).isEmpty = true
  · rw [if_pos h1]
  · rw [if_neg h1]
    have hrem : (fastDedupExpr (c.sends.map (·.enable) ++ c.memory.map (·.enable))).filter
        (fun e => !checkExprNoDfs (PreResult.boolSet (collectBoolAndPre c.constraints))
          (collectFactsFromPre (PreResult.boolSet (collectBoolAndPre c.constraints))
            (PreResult.directBool (collectBoolAndPre c.constraints))
            (PreResult.directList (collectBoolAndPre c.constraints))
            (PreResult.linAffs (collectBoolAndPre c.constraints))
            (PreResult.mulAffs (collectBoolAndPre c.constraints))) e) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have heIn : e ∈ c.sends.map (·.enable) ++ c.memory.map (·.enable) :=
        (mem_of_mem_fastDedupExprAux _ {} [] e he).resolve_left (fun h => by cases h)
      have hconst : e = .const 0 ∨ e = .const 1 := by
        rcases List.mem_append.mp heIn with heS | heM
        · obtain ⟨s, hsIn, rfl⟩ := List.mem_map.mp heS; exact hs s hsIn
        · obtain ⟨m, hmIn, rfl⟩ := List.mem_map.mp heM; exact hm m hmIn
      rcases hconst with rfl | rfl <;> simp [checkExprNoDfs]
    rw [hrem]
    rfl

end Aiur.Tiling.Bridge
