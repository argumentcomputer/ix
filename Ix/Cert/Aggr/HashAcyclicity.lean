import Ix.Aggr.Verification
import Ix.Cert.Aggr.IxVMAConditionalShardBridge
import Ix.Shard.Manifest
import CertiFriProofs.Theory.Oracle.BadEvent
import CertiFriProofs.P3.DigestCard

/-! # Deterministic DAG Acyclicity, BLAKE3 Log Acyclicity & Shard Topological Ordering (`Ix.Cert.Aggr.HashAcyclicity`)

Reduces aggregate well-foundedness to local hypotheses and relates shard ordering to
`ClosedShardPartition.dagClosed`.

1. **Deterministic DAG acyclicity (`aggrDerivation19_wellFounded_of_leafAcyclic`,
   `aggrDerivation19_checkEnv_sound_deterministic`):**
   Because `aggr_pair`, `aggr_pair_structural` (F52), and `aggr_cross_binding` (F55/F57) enforce
   unidirectional left-to-right assumption discharge (`AL ⊆ Aout`, `AR \ Aout ⊆ SL`, and closed
   cross-binding assumptions `AL = AR = Aout = ∅`), structural induction on `AggrDerivation19`
   proves that every derived `.checkEnv` node satisfies well-foundedness of `Dep` on its proved
   subjects under leaf-local well-foundedness for individual and batch claims
   (`hLeafWf`, `hBatchWf`). The semantic conclusion also needs the kernel induction step
   (`hStep`). Under those hypotheses the bound of zero in
   `prob_aggrDerivation19_checkEnv_unsound_le` is a deterministic consequence.
2. **Deterministic log acyclicity & ROM 256-bit security bound (`wellFounded_logDep_of_not_hasBad`,
   `prob_not_wellFounded_logDep_digest_le`):**
   Over any hash-oracle query log `l`, if no fresh query outputs a digest already referenced by
   itself or by an earlier query in `l` (`¬ HasBad (HitsPriorRef refs) l`), then the induced
   content-addressed dependency relation `LogDep refs l` is strictly well-founded (with failure
   probability at most `(R * Q * (Q + 1)) / (2 * 2^256)` in the 256-bit ROM).
3. **Constructive shard topological sort (`closedShardPartition_of_acyclic_shards`):**
   Any finite family of valid conditional shard entries whose shard-level dependency relation is
   acyclic and whose assumptions are covered by the family admits a permutation satisfying
   `ClosedShardPartition` (including `dagClosed`).
-/

set_option autoImplicit false

namespace Ix.Cert.Aggr.HashAcyclicity

open CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.P3 (Digest card_digest)
open IxVM.Refinement (View)

/-! ## Section 1: Deterministic Well-Foundedness of Log-Induced Content-Addressed Dependencies -/

/-- Content-addressed dependency relation induced by a hash-oracle query log `l`:
digest `x` depends on digest `y` if `l` contains a logged query `⟨preimage, x⟩` whose extracted
references `refs preimage` include `y`. -/
def LogDep {X D : Type*} (refs : X → List D) (l : Log (fun _ : X => D)) (x y : D) : Prop :=
  ∃ e ∈ l, e.2 = x ∧ y ∈ refs e.1

/-- Bad event on a fresh hash-oracle query `x` returning digest `d` against prior log `l`:
the freshly sampled digest `d` collides with a reference inside `refs x` (a self-loop) or inside
`refs e.1` for some earlier query `e ∈ l` (a back-reference enabling a hash cycle). -/
def HitsPriorRef {X D : Type*} (refs : X → List D)
    (l : Log (fun _ : X => D)) (x : X) (d : D) : Prop :=
  d ∈ refs x ∨ ∃ e ∈ l, d ∈ refs e.1

/-- Auxiliary last-occurrence rank (`1`-based index, or `0` if absent) of digest `d` among
outputs of a query log suffix starting at position `idx`. -/
def maxPosAux {X D : Type*} [DecidableEq D] (d : D) :
    Nat → Log (fun _ : X => D) → Nat
  | _, [] => 0
  | idx, e :: rest =>
      max (if e.2 = d then idx + 1 else 0) (maxPosAux d (idx + 1) rest)

/-- Last-occurrence rank (`1`-based index, or `0` if never returned as a query output) of digest
`d` in query log `l`. -/
def maxPos {X D : Type*} [DecidableEq D] (l : Log (fun _ : X => D)) (d : D) : Nat :=
  maxPosAux d 0 l

private theorem le_maxPosAux_of_getElem {X D : Type*} [DecidableEq D] {d : D} :
    ∀ (idx : Nat) (l : Log (fun _ : X => D)) (i : Nat) (hi : i < l.length),
      l[i].2 = d → idx + i + 1 ≤ maxPosAux d idx l
  | _, [], _, hi, _ => nomatch hi
  | idx, e :: rest, 0, _, h => by
    simp only [List.getElem_cons_zero] at h
    simp only [maxPosAux, h, ↓reduceIte, Nat.add_zero]
    exact Nat.le_max_left _ _
  | idx, e :: rest, i + 1, hi, h => by
    simp only [List.getElem_cons_succ] at h
    have ih := le_maxPosAux_of_getElem (idx + 1) rest i (Nat.lt_of_succ_lt_succ hi) h
    simp only [maxPosAux]
    exact le_trans (by omega) (Nat.le_max_right _ _)

private theorem le_maxPos_of_getElem {X D : Type*} [DecidableEq D]
    {l : Log (fun _ : X => D)} {i : Nat} (hi : i < l.length) {d : D} (h : l[i].2 = d) :
    i + 1 ≤ maxPos l d := by
  simpa only [maxPos, Nat.zero_add] using le_maxPosAux_of_getElem 0 l i hi h

private theorem maxPosAux_lt_of_forall {X D : Type*} [DecidableEq D] {d : D} {k : Nat}
    (hk : 0 < k) :
    ∀ (idx : Nat) (l : Log (fun _ : X => D)),
      (∀ (i : Nat) (hi : i < l.length), l[i].2 = d → idx + i + 1 < k) →
      maxPosAux d idx l < k
  | _, [], _ => hk
  | idx, e :: rest, hall => by
    simp only [maxPosAux, Nat.max_lt]
    constructor
    · by_cases h : e.2 = d
      · simp only [h, ↓reduceIte]
        simpa only [Nat.add_zero] using hall 0 (Nat.zero_lt_succ _) h
      · simp only [h, ↓reduceIte]
        exact hk
    · refine maxPosAux_lt_of_forall hk (idx + 1) rest fun i hi hd => ?_
      have h' := hall (i + 1) (Nat.succ_lt_succ hi) hd
      omega

private theorem maxPos_lt_of_forall {X D : Type*} [DecidableEq D]
    {l : Log (fun _ : X => D)} {d : D} {k : Nat} (hk : 0 < k)
    (hall : ∀ (i : Nat) (hi : i < l.length), l[i].2 = d → i + 1 < k) :
    maxPos l d < k :=
  maxPosAux_lt_of_forall hk 0 l (by simpa only [Nat.zero_add] using hall)

/-- In any log free of `HitsPriorRef`, every content-addressed edge `LogDep refs l x y`
strictly decreases the last-occurrence rank `maxPos l`. -/
theorem maxPos_lt_of_logDep {X D : Type*} [DecidableEq D]
    {refs : X → List D} {l : Log (fun _ : X => D)}
    (hGood : ¬ HasBad (HitsPriorRef refs) l) {x y : D} (hDep : LogDep refs l x y) :
    maxPos l y < maxPos l x := by
  obtain ⟨e, he, rfl, hy⟩ := hDep
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hx : i + 1 ≤ maxPos l l[i].2 := le_maxPos_of_getElem hi rfl
  have hyLt : maxPos l y < i + 1 := by
    refine maxPos_lt_of_forall (Nat.succ_pos i) fun j hj hlj => ?_
    by_contra hge
    have hij : i ≤ j := by omega
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · apply hGood
      rw [HasBad, hasBadFrom_iff_getElem]
      refine ⟨i, hi, Nat.zero_le _, Or.inl ?_⟩
      simpa only [hlj] using hy
    · apply hGood
      rw [HasBad, hasBadFrom_iff_getElem]
      refine ⟨j, hj, Nat.zero_le _, Or.inr ⟨l[i], ?_, ?_⟩⟩
      · have hiTake : i < (l.take j).length := by
          rw [List.length_take]
          exact Nat.lt_min.mpr ⟨hlt, hi⟩
        have hget : (l.take j)[i]'hiTake = l[i] := List.getElem_take
        rw [← hget]
        exact List.getElem_mem hiTake
      · simpa only [hlj] using hy
  exact Nat.lt_of_lt_of_le hyLt hx

/-- **Deterministic acyclicity from absence of back-references (`wellFounded_logDep_of_not_hasBad`):**
Whenever a hash-oracle log `l` has no `HitsPriorRef` bad entry, the induced content-addressed
dependency relation `fun y x => LogDep refs l x y` is well-founded — directly discharging the
`hWf` hypothesis of `Aggr.aggrDerivation_sound` and `Aggr.aggrDerivation19_*_sound`. -/
theorem wellFounded_logDep_of_not_hasBad {X D : Type*} [DecidableEq D]
    {refs : X → List D} {l : Log (fun _ : X => D)}
    (hGood : ¬ HasBad (HitsPriorRef refs) l) :
    WellFounded (fun y x => LogDep refs l x y) :=
  Subrelation.wf (fun h => maxPos_lt_of_logDep hGood h) (InvImage.wf (maxPos l) Nat.lt_wfRel.wf)

/-! ## Section 2: ROM Probability Bounds for Content-Addressed Acyclicity -/

private theorem fractionLE_mem_list {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
    (ds : List D) :
    FractionLE (fun d : D => d ∈ ds) ((ds.length : ℝ) / Fintype.card D) := by
  refine ⟨ds.toFinset, ?_, fun d hd => List.mem_toFinset.mpr hd⟩
  have hcard : (0 : ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_mul_cancel₀ _ (ne_of_gt hcard)]
  exact_mod_cast List.toFinset_card_le ds

/-- Fraction bound for `HitsPriorRef` on a single fresh query when each preimage references at
most `R` digests: at most `(R / |D|) * (l.length + 1)` of all digests hit a prior reference. -/
theorem fractionLE_hitsPriorRef {X D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
    {refs : X → List D} {R : Nat} (hR : ∀ x, (refs x).length ≤ R)
    (l : Log (fun _ : X => D)) (x : X) :
    FractionLE (HitsPriorRef refs l x) (((R : ℝ) / Fintype.card D) * (l.length + 1)) := by
  have hsingle : ∀ z : X, FractionLE (fun d : D => d ∈ refs z) ((R : ℝ) / Fintype.card D) := by
    intro z
    refine (fractionLE_mem_list (refs z)).mono_right ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hR z) (Nat.cast_nonneg _)
  have hprior : FractionLE (fun d : D => ∃ e ∈ l, d ∈ refs e.1)
      (l.length * ((R : ℝ) / Fintype.card D)) :=
    FractionLE.exists_mem_list l fun e _ => hsingle e.1
  have hor := (hsingle x).or hprior
  exact hor.mono_right (le_of_eq (by ring))

private theorem sum_range_succ_mul (c : ℝ) (Q : Nat) :
    ∑ i ∈ Finset.range Q, c * ((i : ℝ) + 1) = c * Q * (Q + 1) / 2 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **ROM back-reference bound (`prob_hasBad_hitsPriorRef_le`):**
Any `Q`-query computation against a random oracle into finite digest type `D`, whose queries
reference at most `R` digests each, produces a log with a back-reference (`HitsPriorRef`) with
probability at most `R * Q * (Q + 1) / (2 * |D|)`. -/
theorem prob_hasBad_hitsPriorRef_le {X D α : Type*}
    [DecidableEq X] [DecidableEq D] [Fintype D] [Nonempty D]
    {refs : X → List D} {R Q : Nat} (hR : ∀ x, (refs x).length ≤ R)
    {c : OracleComp (fun _ : X => D) α} (hc : c.QueryBound Q) :
    prob (fun _ l => HasBad (HitsPriorRef refs) l) c [] ≤
      ((R : ℝ) * Q * (Q + 1)) / (2 * Fintype.card D) := by
  have hbound := prob_hasBadFrom_le (bad := HitsPriorRef refs)
    (ε := fun n => ((R : ℝ) / Fintype.card D) * ((n : ℝ) + 1))
    (fun n => mul_nonneg (div_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg _)) (by positivity))
    (fun l x _ => fractionLE_hitsPriorRef hR l x) hc []
  refine hbound.trans (le_of_eq ?_)
  simp only [List.length_nil, Nat.zero_add]
  rw [sum_range_succ_mul]
  ring

/-- **ROM acyclicity bound (`prob_not_wellFounded_logDep_le`):**
A `Q`-query adversary fails to induce a well-founded content-addressed dependency relation
`LogDep refs l` with probability at most `R * Q * (Q + 1) / (2 * |D|)`. -/
theorem prob_not_wellFounded_logDep_le {X D α : Type*}
    [DecidableEq X] [DecidableEq D] [Fintype D] [Nonempty D]
    {refs : X → List D} {R Q : Nat} (hR : ∀ x, (refs x).length ≤ R)
    {c : OracleComp (fun _ : X => D) α} (hc : c.QueryBound Q) :
    prob (fun _ l => ¬ WellFounded (fun y x => LogDep refs l x y)) c [] ≤
      ((R : ℝ) * Q * (Q + 1)) / (2 * Fintype.card D) := by
  refine (prob_mono (fun _ l hnot => ?_) c []).trans (prob_hasBad_hitsPriorRef_le hR hc)
  by_contra hgood
  exact hnot (wellFounded_logDep_of_not_hasBad hgood)

/-- **256-bit ROM acyclicity bound over `CertiFri.P3.Digest` (`|Digest| = 2^256`):**
Discharges `WellFounded (fun y x => LogDep refs l x y)` unconditionally in the 256-bit ROM
with failure probability at most `R * Q * (Q + 1) / (2 * 2^256)`. -/
theorem prob_not_wellFounded_logDep_digest_le {X α : Type*} [DecidableEq X]
    {refs : X → List Digest} {R Q : Nat} (hR : ∀ x, (refs x).length ≤ R)
    {c : OracleComp (fun _ : X => Digest) α} (hc : c.QueryBound Q) :
    prob (fun _ l => ¬ WellFounded (fun y x => LogDep refs l x y)) c [] ≤
      ((R : ℝ) * Q * (Q + 1)) / (2 * (2 : ℝ) ^ 256) := by
  have h := prob_not_wellFounded_logDep_le (D := Digest) hR hc
  rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h

/-! ## Section 2b: Deterministic DAG Acyclicity via Unidirectional Discharge (F52) -/

/-- Node-level acyclicity invariant carried across all 19 aggregation shapes:
at every `.checkEnv _ S A _ _ _` node, the dependency relation restricted to proved subjects
`S` whose targets are not left open in `A` is well-founded. -/
def CheckEnvAcyclic {α β γ δ ε κ ι : Type} (sem : Aggr.AggrSemantics α β γ δ ε κ ι) :
    Aggr.AggrNodeStmt α β γ δ ε κ ι → Prop
  | .checkEnv _ S A _ _ _ => WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y)
  | _ => True

private theorem wellFounded_of_unidirectional_join {α : Type} {Dep : α → α → Prop}
    {SL AL SR AR Sout Aout : α → Prop}
    (hClL : ∀ x y, SL x → Dep x y → SL y ∨ AL y)
    (hClR : ∀ x y, SR x → Dep x y → SR y ∨ AR y)
    (hJoin : Aggr.JoinRel SL AL SR AR Sout Aout)
    (hWfL : WellFounded (fun y x => SL x ∧ SL y ∧ ¬ AL y ∧ Dep x y))
    (hWfR : WellFounded (fun y x => SR x ∧ SR y ∧ ¬ AR y ∧ Dep x y)) :
    WellFounded (fun y x => Sout x ∧ Sout y ∧ ¬ Aout y ∧ Dep x y) := by
  let Rout : α → α → Prop := fun y x => Sout x ∧ Sout y ∧ ¬ Aout y ∧ Dep x y
  have hAccL : ∀ x, SL x → Acc Rout x := by
    intro x
    induction x using hWfL.induction with
    | h x ih =>
      intro hxL
      refine Acc.intro x fun y hy => ?_
      obtain ⟨_, _, hNotAout, hDep⟩ := hy
      have hNotAL : ¬ AL y := fun hAL => hNotAout (hJoin.left_preserved y hAL)
      have hyL : SL y := (hClL x y hxL hDep).elim id (fun hAL => absurd hAL hNotAL)
      exact ih y ⟨hxL, hyL, hNotAL, hDep⟩ hyL
  have hAccR : ∀ x, SR x → Acc Rout x := by
    intro x
    induction x using hWfR.induction with
    | h x ih =>
      intro hxR
      refine Acc.intro x fun y hy => ?_
      obtain ⟨_, _, hNotAout, hDep⟩ := hy
      by_cases hAR : AR y
      · exact hAccL y (hJoin.discharge_right y hAR hNotAout)
      · have hyR : SR y := (hClR x y hxR hDep).elim id (fun h => absurd h hAR)
        exact ih y ⟨hxR, hyR, hAR, hDep⟩ hyR
  refine WellFounded.intro fun x => Acc.intro x fun y hy => ?_
  rcases (hJoin.subjects_iff y).mp hy.2.1 with hyL | hyR
  · exact hAccL y hyL
  · exact hAccR y hyR

private theorem wellFounded_of_closed_union {α : Type} {Dep : α → α → Prop}
    {SL SR Sout : α → Prop}
    (hClL : ∀ x y, SL x → Dep x y → SL y ∨ False)
    (hClR : ∀ x y, SR x → Dep x y → SR y ∨ False)
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x)
    (hWfL : WellFounded (fun y x => SL x ∧ SL y ∧ ¬ False ∧ Dep x y))
    (hWfR : WellFounded (fun y x => SR x ∧ SR y ∧ ¬ False ∧ Dep x y)) :
    WellFounded (fun y x => Sout x ∧ Sout y ∧ ¬ False ∧ Dep x y) := by
  let Rout : α → α → Prop := fun y x => Sout x ∧ Sout y ∧ ¬ False ∧ Dep x y
  have hAccL : ∀ x, SL x → Acc Rout x := by
    intro x
    induction x using hWfL.induction with
    | h x ih =>
      intro hxL
      refine Acc.intro x fun y hy => ?_
      have hyL : SL y := (hClL x y hxL hy.2.2.2).elim id False.elim
      exact ih y ⟨hxL, hyL, not_false, hy.2.2.2⟩ hyL
  have hAccR : ∀ x, SR x → Acc Rout x := by
    intro x
    induction x using hWfR.induction with
    | h x ih =>
      intro hxR
      refine Acc.intro x fun y hy => ?_
      have hyR : SR y := (hClR x y hxR hy.2.2.2).elim id False.elim
      exact ih y ⟨hxR, hyR, not_false, hy.2.2.2⟩ hyR
  refine WellFounded.intro fun x => Acc.intro x fun y hy => ?_
  rcases (hSubj y).mp hy.2.1 with hyL | hyR
  · exact hAccL y hyL
  · exact hAccR y hyR

/-- **Deterministic DAG acyclicity by structural induction on `AggrDerivation19` (F52):**
Given ONLY leaf-local acyclicity (`hLeafWf` for single shards and `hBatchWf` for range-root
batches), EVERY node in an `AggrDerivation19` tree satisfies `CheckEnvAcyclic`: unidirectional
right-from-left discharge (`AL ⊆ Aout`, `AR \ Aout ⊆ SL`) and closed cross-binding joins
(`AL = AR = Aout = ∅`) deterministically rule out inter-shard dependency cycles with ZERO
global `WellFounded sem.Dep` hypothesis and ZERO oracle-log assumption. -/
theorem aggrDerivation19_wellFounded_of_leafAcyclic
    {α β γ δ ε κ ι : Type}
    {sem : Aggr.AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → Aggr.ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    {stmt : Aggr.AggrNodeStmt α β γ δ ε κ ι}
    (hDeriv : Aggr.AggrDerivation19 sem batchClaim stmt) :
    CheckEnvAcyclic sem stmt := by
  induction hDeriv with
  | leaf hLeaf => exact hLeafWf _ _ _ _ _ hLeaf
  | bindingLeaf _ => trivial
  | evalDischargerLeaf _ => trivial
  | wrap _ ih => exact ih
  | pairFlat _ hL hR hJoin _ ihL ihR =>
    exact wellFounded_of_unidirectional_join
      (Aggr.aggrDerivation19_invariant hL).2.1
      (Aggr.aggrDerivation19_invariant hR).2.1
      hJoin ihL ihR
  | pairStructural _ hL hR hJoin _ ihL ihR =>
    exact wellFounded_of_unidirectional_join
      (Aggr.aggrDerivation19_invariant hL).2.1
      (Aggr.aggrDerivation19_invariant hR).2.1
      hJoin.toJoinRel ihL ihR
  | rangeLeaf _ => trivial
  | rangeJoin _ _ _ _ => trivial
  | rangeRoot _ _ _ hClaim _ => exact hBatchWf _ _ _ _ _ _ hClaim
  | dischargeBinding _ _ ihC _ => exact ihC
  | crossBinding hL hR _ _ _ _ hSubj _ ihL ihR =>
    exact wellFounded_of_closed_union
      (Aggr.aggrDerivation19_invariant hL).2.1
      (Aggr.aggrDerivation19_invariant hR).2.1
      hSubj ihL ihR
  | catalogJoin _ _ _ _ _ _ _ => trivial
  | dynamicLink _ => trivial
  | dischargeEvalStep _ _ _ _ _ ihC _ => exact ihC
  | dischargeEvalAll _ _ _ _ _ ihC _ => exact ihC
  | dischargeEvalViaDynamicLink _ _ _ _ _ _ ihC _ => exact ihC

/-- **Deterministic End-to-End 19-Shape Unlinked `CheckEnv` Soundness (F52):**
For any closed, unlinked `CheckEnv` root (`validator ∈ {3, 5}`, `A = ∅`, `EvalA = ∅`,
`Linked = ∅`) derived by `AggrDerivation19`, every subject `x ∈ S` satisfies
`Valid mode.bindingOf Ax x` assuming ONLY leaf-local acyclicity (`hLeafWf`, `hBatchWf`)
and the single-constant induction step `hStep` — with NO global `WellFounded sem.Dep`
and NO `hDepEq` oracle-log coupling hypothesis. -/
theorem aggrDerivation19_checkEnv_sound_deterministic
    {α β γ δ ε κ ι : Type}
    {sem : Aggr.AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → Aggr.ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {Valid : δ → (β → Prop) → α → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {mode : Aggr.ValidatorMode δ} {S : α → Prop} {Ax : β → Prop}
    (hDis : mode.isBindingDischarged = true)
    (hDeriv : Aggr.AggrDerivation19 sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    ∀ x, S x → Valid mode.bindingOf Ax x := by
  have hWf : WellFounded (fun y x => S x ∧ S y ∧ ¬ False ∧ sem.Dep x y) :=
    aggrDerivation19_wellFounded_of_leafAcyclic hLeafWf hBatchWf hDeriv
  obtain ⟨hChk, hCl, _⟩ := Aggr.aggrDerivation19_invariant hDeriv
  have hCond : mode.bindingCond sem.BindingValid := by
    cases mode <;> simp [Aggr.ValidatorMode.isBindingDischarged, Aggr.ValidatorMode.bindingCond] at hDis ⊢
  have hChecked := hChk hCond
  have hClosed : ∀ x y, S x → sem.Dep x y → S y := fun x y hx hDep =>
    (hCl x y hx hDep).elim id False.elim
  intro x
  induction x using hWf.induction with
  | h x ih =>
    intro hx
    exact hStep _ _ x (hChecked x hx) fun y hDep =>
      ih y ⟨hx, hClosed x y hx hDep, not_false, hDep⟩ (hClosed x y hx hDep)

/-- **Deterministic End-to-End 19-Shape Linked `CheckEnv` Soundness (F52 + F46):**
For any closed Mode-3a validator `12` (`linked b`) root with `A = ∅`, `EvalA = ∅`, and
explicit `Linked` accumulator, every subject `x ∈ S` satisfies `Valid b Ax Linked x`
assuming ONLY leaf-local acyclicity (`hLeafWf`, `hBatchWf`) and `hStep`. -/
theorem aggrDerivation19_linked_checkEnv_sound_deterministic
    {α β γ δ ε κ ι : Type}
    {sem : Aggr.AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → Aggr.ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {Valid : δ → (β → Prop) → (ι → Prop) → α → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    {b : δ} {S : α → Prop} {Ax : β → Prop} {Linked : ι → Prop}
    (hDeriv : Aggr.AggrDerivation19 sem batchClaim
      (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked)) :
    ∀ x, S x → Valid b Ax Linked x := by
  have hWf : WellFounded (fun y x => S x ∧ S y ∧ ¬ False ∧ sem.Dep x y) :=
    aggrDerivation19_wellFounded_of_leafAcyclic hLeafWf hBatchWf hDeriv
  obtain ⟨hChk, hCl, _⟩ := Aggr.aggrDerivation19_invariant hDeriv
  have hChecked := hChk trivial
  have hClosed : ∀ x y, S x → sem.Dep x y → S y := fun x y hx hDep =>
    (hCl x y hx hDep).elim id False.elim
  intro x
  induction x using hWf.induction with
  | h x ih =>
    intro hx
    exact hStep _ _ _ x (hChecked x hx) fun y hDep =>
      ih y ⟨hx, hClosed x y hx hDep, not_false, hDep⟩ (hClosed x y hx hDep)

/-- **Zero-Probability Unsoundness of `AggrDerivation19` Without `hDepEq` (F52):**
Because unidirectional DAG-ordered discharge guarantees acyclicity deterministically from
leaf-local acyclicity (`hLeafWf`, `hBatchWf`), the probability that ANY oracle adversary
produces a closed unlinked `AggrDerivation19` root with an invalid subject `x ∈ S` is
identically `0` — completely retiring the prior `hDepEq` oracle-log coupling hypothesis. -/
theorem prob_aggrDerivation19_checkEnv_unsound_le
    {X β γ δ ε κ ι α : Type} [DecidableEq X]
    (semOf : Log (fun _ : X => Digest) → Aggr.AggrSemantics Digest β γ δ ε κ ι)
    (batchClaim : Log (fun _ : X => Digest) → Nat → Aggr.ValidatorMode δ →
      (Digest → Prop) → (Digest → Prop) → (β → Prop) → (γ → Prop) → Prop)
    (Valid : Log (fun _ : X => Digest) → δ → (β → Prop) → Digest → Prop)
    (hLeafWf : ∀ l mode S A Ax EvalA, Aggr.LeafValid19 (semOf l) mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ (semOf l).Dep x y))
    (hBatchWf : ∀ l batchId mode S A Ax EvalA, batchClaim l batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ (semOf l).Dep x y))
    (hStep : ∀ l b Ax x, (semOf l).Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, (semOf l).Dep x y → Valid l b Ax y) → Valid l b Ax x)
    (c : OracleComp (fun _ : X => Digest) α)
    (modeOf : α → Aggr.ValidatorMode δ)
    (SOf : α → Digest → Prop)
    (AxOf : α → β → Prop) :
    prob (fun a l =>
        (modeOf a).isBindingDischarged = true ∧
        Aggr.AggrDerivation19 (semOf l) (batchClaim l)
          (.checkEnv (modeOf a) (SOf a) (fun _ => False) (AxOf a) (fun _ => False) (fun _ => False)) ∧
        ∃ x, SOf a x ∧ ¬ Valid l (modeOf a).bindingOf (AxOf a) x) c [] ≤ 0 := by
  refine (prob_mono (fun a l hbad => ?_) c []).trans (le_of_eq (prob_false c []))
  obtain ⟨hDis, hDeriv, x, hxS, hxNotValid⟩ := hbad
  exact hxNotValid (aggrDerivation19_checkEnv_sound_deterministic
    (hLeafWf l) (hBatchWf l) (hStep l) hDis hDeriv x hxS)

/-! ## Section 3: Constructive Topological Sort for `ClosedShardPartition.dagClosed` -/

/-- Shard-level dependency relation: shard `e₁` depends on shard `e₂` when `e₁` assumes an
address that `e₂` proves as one of its claimed seeds. -/
def ShardPairDep (e₁ e₂ : ShardClaimEntry) : Prop :=
  ∃ x ∈ e₁.asms, x ∈ e₂.seeds

private theorem closedShardPartition_topo_aux
    {a : Address} {assumed : Bool} {V : View} :
    ∀ (n : Nat) (placed remaining : List (IxVM.Refinement.Digest × ShardClaimEntry)),
      remaining.length = n →
      (∀ p ∈ placed ++ remaining, ShardEntryValid p.1 a assumed V p.2) →
      (∀ (k : Nat) (hk : k < placed.length),
        ∀ x ∈ placed[k].2.asms, ∃ (j : Nat) (hj : j < k),
          x ∈ (placed[j]'(Nat.lt_trans hj hk)).2.seeds) →
      (∀ p ∈ remaining, ∀ x ∈ p.2.asms, ∃ q ∈ placed ++ remaining, x ∈ q.2.seeds) →
      (∀ p ∈ remaining, ¬ Aggr.DepPath
        (fun p₁ p₂ => p₁ ∈ remaining ∧ p₂ ∈ remaining ∧ ShardPairDep p₁.2 p₂.2) p p) →
      ∃ ext : List (IxVM.Refinement.Digest × ShardClaimEntry),
        ext.Perm remaining ∧
        ClosedShardPartition ((placed ++ ext).map Prod.fst) a assumed V
          ((placed ++ ext).map Prod.snd)
  | 0, placed, remaining, hlen, hValid, hDag, _, _ => by
    cases remaining with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨[], List.Perm.refl [], ?_⟩
      simp only [List.append_nil] at hValid ⊢
      refine ⟨by simp, ?_, ?_⟩
      · intro k hk
        have hk' : k < placed.length := by simpa using hk
        simpa using hValid placed[k] (List.getElem_mem hk')
      · intro k hk x hx
        have hk' : k < placed.length := by simpa using hk
        have hx' : x ∈ placed[k].2.asms := by simpa using hx
        obtain ⟨j, hj, hseed⟩ := hDag k hk' x hx'
        exact ⟨j, hj, by simpa using hseed⟩
  | n + 1, placed, remaining, hlen, hValid, hDag, hCov, hAcyc => by
    have hwf := Aggr.wellFounded_of_finite_acyclic
      (S := fun p => p ∈ remaining)
      (Dep := fun p₁ p₂ => ShardPairDep p₁.2 p₂.2)
      remaining (fun _ h => h) hAcyc
    have hne : ∃ p, p ∈ remaining := by
      cases remaining with
      | nil => simp at hlen
      | cons hd _ => exact ⟨hd, List.mem_cons_self⟩
    let p₀ := hwf.min {p | p ∈ remaining} hne
    have hp₀Mem : p₀ ∈ remaining := hwf.min_mem {p | p ∈ remaining} hne
    have hp₀Min : ∀ q ∈ remaining, ¬ ShardPairDep p₀.2 q.2 := by
      intro q hq hdep
      exact hwf.not_lt_min {p | p ∈ remaining} hq ⟨hp₀Mem, hq, hdep⟩
    obtain ⟨l₁, l₂, hremEq⟩ := List.append_of_mem hp₀Mem
    let remaining' := l₁ ++ l₂
    have hpermStep : (p₀ :: remaining').Perm remaining := by
      rw [hremEq]
      exact List.perm_middle.symm
    have hlen' : remaining'.length = n := by
      have h1 := hpermStep.length_eq
      simp only [List.length_cons] at h1
      omega
    have hsubRem : ∀ q ∈ remaining', q ∈ remaining := fun q hq =>
      hpermStep.subset (List.mem_cons_of_mem p₀ hq)
    let placed' := placed ++ [p₀]
    have hmemEq : ∀ q, q ∈ placed' ++ remaining' ↔ q ∈ placed ++ remaining := by
      intro q
      simp only [placed', List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false]
      constructor
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inr hp₀Mem
        · exact Or.inr (hsubRem q h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp (hpermStep.symm.subset h) with rfl | h'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h')
    have hValid' : ∀ p ∈ placed' ++ remaining', ShardEntryValid p.1 a assumed V p.2 :=
      fun p hp => hValid p ((hmemEq p).mp hp)
    have hDag' : ∀ (k : Nat) (hk : k < placed'.length),
        ∀ x ∈ placed'[k].2.asms, ∃ (j : Nat) (hj : j < k),
          x ∈ (placed'[j]'(Nat.lt_trans hj hk)).2.seeds := by
      intro k hk x hx
      have hplen : placed'.length = placed.length + 1 := by simp [placed']
      by_cases hlt : k < placed.length
      · have hget : placed'[k] = placed[k] := List.getElem_append_left hlt
        rw [hget] at hx
        obtain ⟨j, hj, hseed⟩ := hDag k hlt x hx
        refine ⟨j, hj, ?_⟩
        have hgetj : placed'[j]'(Nat.lt_trans hj hk) = placed[j]'(Nat.lt_trans hj hlt) :=
          List.getElem_append_left (Nat.lt_trans hj hlt)
        rw [hgetj]
        exact hseed
      · have hkeq : k = placed.length := by omega
        subst hkeq
        have hget : placed'[placed.length] = p₀ := by simp [placed']
        rw [hget] at hx
        obtain ⟨q, hqMem, hqSeed⟩ := hCov p₀ hp₀Mem x hx
        rcases List.mem_append.mp hqMem with hqPl | hqRem
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hqPl
          refine ⟨j, hj, ?_⟩
          have hgetj : placed'[j]'(Nat.lt_trans hj hk) = placed[j] :=
            List.getElem_append_left hj
          rw [hgetj]
          exact hqSeed
        · exact False.elim (hp₀Min q hqRem ⟨x, hx, hqSeed⟩)
    have hCov' : ∀ p ∈ remaining', ∀ x ∈ p.2.asms, ∃ q ∈ placed' ++ remaining', x ∈ q.2.seeds := by
      intro p hp x hx
      obtain ⟨q, hq, hseed⟩ := hCov p (hsubRem p hp) x hx
      exact ⟨q, (hmemEq q).mpr hq, hseed⟩
    have hAcyc' : ∀ p ∈ remaining', ¬ Aggr.DepPath
        (fun p₁ p₂ => p₁ ∈ remaining' ∧ p₂ ∈ remaining' ∧ ShardPairDep p₁.2 p₂.2) p p := by
      intro p hp hpath
      have hLift : ∀ {u v},
          Aggr.DepPath (fun p₁ p₂ => p₁ ∈ remaining' ∧ p₂ ∈ remaining' ∧ ShardPairDep p₁.2 p₂.2) u v →
          Aggr.DepPath (fun p₁ p₂ => p₁ ∈ remaining ∧ p₂ ∈ remaining ∧ ShardPairDep p₁.2 p₂.2) u v := by
        intro u v h
        induction h with
        | single h1 => exact .single ⟨hsubRem _ h1.1, hsubRem _ h1.2.1, h1.2.2⟩
        | step h1 _ ih => exact .step ⟨hsubRem _ h1.1, hsubRem _ h1.2.1, h1.2.2⟩ ih
      exact hAcyc p (hsubRem p hp) (hLift hpath)
    obtain ⟨ext', hpermExt', hPart⟩ :=
      closedShardPartition_topo_aux n placed' remaining' hlen' hValid' hDag' hCov' hAcyc'
    refine ⟨p₀ :: ext', (hpermExt'.cons p₀).trans hpermStep, ?_⟩
    simpa only [placed', List.append_assoc, List.singleton_append] using hPart

/-- **Constructive topological sort for `ClosedShardPartition` (`closedShardPartition_of_acyclic_shards`):**
Given any finite list of valid `(digest, ShardClaimEntry)` pairs whose assumptions are all covered
by seeds within the list and whose shard-level dependency graph (`ShardPairDep`) has no cycles,
there exists a permutation `perm` of `pairs` satisfying `ClosedShardPartition` (including
`dagClosed`). -/
theorem closedShardPartition_of_acyclic_shards
    {a : Address} {assumed : Bool} {V : View}
    (pairs : List (IxVM.Refinement.Digest × ShardClaimEntry))
    (hValid : ∀ p ∈ pairs, ShardEntryValid p.1 a assumed V p.2)
    (hCovered : ∀ p ∈ pairs, ∀ x ∈ p.2.asms, ∃ q ∈ pairs, x ∈ q.2.seeds)
    (hAcyc : ∀ p ∈ pairs, ¬ Aggr.DepPath
      (fun p₁ p₂ => p₁ ∈ pairs ∧ p₂ ∈ pairs ∧ ShardPairDep p₁.2 p₂.2) p p) :
    ∃ perm : List (IxVM.Refinement.Digest × ShardClaimEntry),
      perm.Perm pairs ∧
      ClosedShardPartition (perm.map Prod.fst) a assumed V (perm.map Prod.snd) := by
  obtain ⟨ext, hperm, hPart⟩ := closedShardPartition_topo_aux pairs.length [] pairs rfl
    (by simpa using hValid) (fun _ hk => nomatch hk) (by simpa using hCovered) hAcyc
  exact ⟨ext, hperm, by simpa using hPart⟩

/-! ## Section 4: Axiom Audit Fences -/

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.wellFounded_logDep_of_not_hasBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wellFounded_logDep_of_not_hasBad

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.prob_not_wellFounded_logDep_digest_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_not_wellFounded_logDep_digest_le

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.aggrDerivation19_wellFounded_of_leafAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrDerivation19_wellFounded_of_leafAcyclic

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.aggrDerivation19_checkEnv_sound_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrDerivation19_checkEnv_sound_deterministic

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.prob_aggrDerivation19_checkEnv_unsound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_aggrDerivation19_checkEnv_unsound_le

/-- **DAG-closed shard partition from a certified executable shard rank (`IX-18`):**
Whenever the executable rank certificate `Ix.Shard.isValidShardRank deps rank = true`
holds and every shard-level assumption dependency (`ShardPairDep`) between entries in
`pairs` is recorded in `Ix.Shard.ShardDepRel deps`, `pairs` admits a permutation
satisfying `ClosedShardPartition` (including `dagClosed`). -/
theorem closedShardPartition_of_validShardRank
    {a : Address} {assumed : Bool} {V : View}
    {deps : Array (Array Nat)} {rank : Array Nat}
    (hRank : Ix.Shard.isValidShardRank deps rank = true)
    (pairs : List (IxVM.Refinement.Digest × ShardClaimEntry))
    (idxOf : (IxVM.Refinement.Digest × ShardClaimEntry) → Nat)
    (hValid : ∀ p ∈ pairs, ShardEntryValid p.1 a assumed V p.2)
    (hCovered : ∀ p ∈ pairs, ∀ x ∈ p.2.asms, ∃ q ∈ pairs, x ∈ q.2.seeds)
    (hEdge : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, ShardPairDep p₁.2 p₂.2 →
      Ix.Shard.ShardDepRel deps (idxOf p₁) (idxOf p₂)) :
    ∃ perm : List (IxVM.Refinement.Digest × ShardClaimEntry),
      perm.Perm pairs ∧
      ClosedShardPartition (perm.map Prod.fst) a assumed V (perm.map Prod.snd) := by
  refine closedShardPartition_of_acyclic_shards pairs hValid hCovered fun p _ hpath => ?_
  have hShardPath : ∀ {u v},
      Aggr.DepPath (fun p₁ p₂ => p₁ ∈ pairs ∧ p₂ ∈ pairs ∧ ShardPairDep p₁.2 p₂.2) u v →
      Ix.Shard.ShardDepPath deps (idxOf u) (idxOf v) := by
    intro u v hp
    induction hp with
    | single h1 => exact .single (hEdge _ h1.1 _ h1.2.1 h1.2.2)
    | step h1 _ ih => exact .step (hEdge _ h1.1 _ h1.2.1 h1.2.2) ih
  exact Ix.Shard.shardDepRel_acyclic_of_validRank hRank (idxOf p) (hShardPath hpath)

/-- **DAG-closed shard partition from Kahn topological sort (`IX-18`):**
Acceptance by `Ix.Shard.findShardTopoOrder` implies a `ClosedShardPartition` permutation
satisfying `dagClosed`. -/
theorem closedShardPartition_of_findShardTopoOrder
    {a : Address} {assumed : Bool} {V : View}
    {deps : Array (Array Nat)} {order : Array Nat}
    (hTopo : Ix.Shard.findShardTopoOrder deps = some order)
    (pairs : List (IxVM.Refinement.Digest × ShardClaimEntry))
    (idxOf : (IxVM.Refinement.Digest × ShardClaimEntry) → Nat)
    (hValid : ∀ p ∈ pairs, ShardEntryValid p.1 a assumed V p.2)
    (hCovered : ∀ p ∈ pairs, ∀ x ∈ p.2.asms, ∃ q ∈ pairs, x ∈ q.2.seeds)
    (hEdge : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, ShardPairDep p₁.2 p₂.2 →
      Ix.Shard.ShardDepRel deps (idxOf p₁) (idxOf p₂)) :
    ∃ perm : List (IxVM.Refinement.Digest × ShardClaimEntry),
      perm.Perm pairs ∧
      ClosedShardPartition (perm.map Prod.fst) a assumed V (perm.map Prod.snd) :=
  closedShardPartition_of_validShardRank
    (Ix.Shard.isValidShardTopoOrder_validRank (Ix.Shard.findShardTopoOrder_valid hTopo))
    pairs idxOf hValid hCovered hEdge

/-- **DAG-closed shard partition from the executable partition gate (`IX-18`):**
Acceptance by `Ix.Shard.shardPartitionDagOk` implies a `ClosedShardPartition` permutation
satisfying `dagClosed`. -/
theorem closedShardPartition_of_shardPartitionDagOk
    {a : Address} {assumed : Bool} {V : View}
    {numShards : Nat} {owned : Array (Array Address)}
    {edges : Std.HashMap Address (Array Address)}
    (hDag : Ix.Shard.shardPartitionDagOk numShards owned edges = true)
    (pairs : List (IxVM.Refinement.Digest × ShardClaimEntry))
    (idxOf : (IxVM.Refinement.Digest × ShardClaimEntry) → Nat)
    (hValid : ∀ p ∈ pairs, ShardEntryValid p.1 a assumed V p.2)
    (hCovered : ∀ p ∈ pairs, ∀ x ∈ p.2.asms, ∃ q ∈ pairs, x ∈ q.2.seeds)
    (hEdge : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, ShardPairDep p₁.2 p₂.2 →
      Ix.Shard.ShardDepRel (Ix.Shard.shardDepsOf numShards owned edges) (idxOf p₁) (idxOf p₂)) :
    ∃ perm : List (IxVM.Refinement.Digest × ShardClaimEntry),
      perm.Perm pairs ∧
      ClosedShardPartition (perm.map Prod.fst) a assumed V (perm.map Prod.snd) := by
  unfold Ix.Shard.shardPartitionDagOk at hDag
  cases hf : Ix.Shard.findShardTopoOrder (Ix.Shard.shardDepsOf numShards owned edges) with
  | none => rw [hf] at hDag; cases hDag
  | some order => exact closedShardPartition_of_findShardTopoOrder hf pairs idxOf hValid hCovered hEdge

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.closedShardPartition_of_acyclic_shards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedShardPartition_of_acyclic_shards

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.closedShardPartition_of_validShardRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedShardPartition_of_validShardRank

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.closedShardPartition_of_findShardTopoOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedShardPartition_of_findShardTopoOrder

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.closedShardPartition_of_shardPartitionDagOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedShardPartition_of_shardPartitionDagOk

end Ix.Cert.Aggr.HashAcyclicity
