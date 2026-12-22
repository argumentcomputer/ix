import Aiur.Optimized.Vectorize
import Aiur.Optimized.Grouping.Plan
import Aiur.Optimized.Grouping.Memo
import Aiur.Optimized.Depth.Grouped
import Aiur.MultiStarkSpec
import Aiur.Tiling.Enables
import Aiur.Library.U32.Goldilocks

/-!
# Certified Horizontal Chip Vectorization Plan, Multi-STARK Lowering & Eligibility Pass

Connects `Aiur.Optimized.Vectorize` (`vectorizeChip` / `checkVectorize` / `isZeroSilent`)
end-to-end to:

1. **Multi-STARK AIR Lowering (`lowerVectorizedChip`, `lowerVectorizedFullSystem`):**
   Lowers a `K`-lane horizontally vectorized activated chip (`chip = Activation.compile src`)
   into a Multi-STARK `CircuitInput` of width `K * (chip.numVars + 1)`:
   * lane `j ∈ 0 .. K - 1` occupies columns `[j * W, (j + 1) * W)` where `W = chip.numVars`,
     with per-lane activation selector at `j * W + src.numVars`,
   * per-lane multiplicity column `mult_j` sits at `K * W + j`,
   * padding constraints `(1 - main(j * W + src.numVars)) * main(K * W + j) = 0`,
   * `K` receive pulls (`CALL` channel) followed by `K × sends` and `K × memory` pushes.
   Falls back definitionally to `MultiStarkSpec.lowerSingleChip` when `K ≤ 1`.
   Proves `lowerVectorizedChip_maxAirDegree` (zero degree increase),
   `lowerVectorizedChip_row_sound` (every lane satisfies `Activation.compile` row validity and
   zero-multiplicity padding), and `lowerVectorizedChip_logup_sum_eq` (exact per-lane
   algebraic LogUp rational-sum decomposition, composing with `MultiStarkSpec.retune_logup_equiv`).

2. **Certified `VectorizedPlan` Over `Grouping.Plan` & Depth-Pass Composition:**
   Overlays a set of certified `K`-lane vectorized ungrouped single chips onto any
   `Grouping.Plan source id` without changing `Grouping` or `Depth`:
   * `VectorizedPlan.checkValid` / `VectorizedPlan.build`: fail-closed structural certificate
     ensuring disjointness from grouped chips, distinct names, `2 ≤ K`, `checkVectorize`,
     and `isZeroSilent`.
   * `VectorizedPlan.weightedRowCount`: weights each `K`-lane physical row by `K` and each
     scalar/grouped row by `1`, matching the `MAX_BATCH_ROWS = 2^39` logical row bound.
   * `VectorizedPlan.checkMemo_sound` & `VectorizedPlan.packWeightedRows_complete`: exact
     bidirectional equivalence with `Grouping.Plan.checkMemo` and exact `⌈N_e / K⌉` physical
     row count per vectorized chip.
   * `depth_vectorized_grouped_activated_heap_sound_goldilocks`: composes directly with
     `Modules.Prepared.depth_grouped_activated_heap_sound_goldilocks` under the weighted
     row bound `vplan.weightedRowCount rows ≤ 2^39`.

3. **Quotient-Slot & FFT-Cost Eligibility Selector (`selectVectorizePlan`):**
   Selects `K ∈ {4, 2}` for narrow hot ungrouped single chips (`main_width ≤ 30`), enforcing
   the GPU quotient-evaluator shared-memory slot ceiling (`estSlots < 195`, parameterized by
   `pinned` / `streamedZeros` / `streamed`), quotient-degree invariance (`qVec ≤ qOrig`),
   Protocol v6 verifying-key `u16` width bounds, boolean lookup enables (`checkChipEnables`),
   and strict Multi-STARK v6 `ExtVal3` FFT-cost reduction.

Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace Aiur.Optimized.Vectorize

open Aiur Aiur.Circuit Aiur.Optimized

/-! ## 1. Multi-STARK AIR Lowering of `K`-Lane Vectorized Activated Chips -/

section MultiStarkLowering

variable {F : Type}

private theorem sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ rest ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem shiftExpr_zero (p : Circuit.ArithExpr F) : shiftExpr 0 p = p := by
  induction p with
  | const _ => rfl
  | var _ => simp [shiftExpr]
  | add a b iha ihb => simp [shiftExpr, iha, ihb]
  | sub a b iha ihb => simp [shiftExpr, iha, ihb]
  | mul a b iha ihb => simp [shiftExpr, iha, ihb]

/-- Maximum syntactic AIR degree across a list of AIR expressions. -/
def maxAirDegree (es : List (MultiStarkSpec.AirExpr F)) : Nat :=
  es.foldl (fun acc e => max acc e.degree) 0

private theorem foldl_maxAir_init (es : List (MultiStarkSpec.AirExpr F)) (init : Nat) :
    es.foldl (fun acc e => max acc e.degree) init = max init (maxAirDegree es) := by
  unfold maxAirDegree
  induction es generalizing init with
  | nil => simp
  | cons e rest ih =>
      simp only [List.foldl_cons]
      rw [ih (max init e.degree), ih (max 0 e.degree), Nat.zero_max, Nat.max_assoc]

theorem maxAirDegree_append (xs ys : List (MultiStarkSpec.AirExpr F)) :
    maxAirDegree (xs ++ ys) = max (maxAirDegree xs) (maxAirDegree ys) := by
  unfold maxAirDegree
  rw [List.foldl_append, foldl_maxAir_init]
  rfl

theorem maxAirDegree_cons (x : MultiStarkSpec.AirExpr F) (xs : List (MultiStarkSpec.AirExpr F)) :
    maxAirDegree (x :: xs) = max x.degree (maxAirDegree xs) := by
  simpa [maxAirDegree] using foldl_maxAir_init xs x.degree

@[simp] theorem lowerPoly_degree (p : Circuit.ArithExpr F) :
    (MultiStarkSpec.lowerPoly p).degree = p.degree := by
  induction p with
  | const _ | var _ => rfl
  | add a b iha ihb =>
      simp [MultiStarkSpec.lowerPoly, MultiStarkSpec.AirExpr.degree,
        Scalar.Circuit.ArithExpr.degree, iha, ihb]
  | sub a b iha ihb =>
      simp [MultiStarkSpec.lowerPoly, MultiStarkSpec.AirExpr.degree,
        Scalar.Circuit.ArithExpr.degree, iha, ihb]
  | mul a b iha ihb =>
      simp [MultiStarkSpec.lowerPoly, MultiStarkSpec.AirExpr.degree,
        Scalar.Circuit.ArithExpr.degree, iha, ihb]

private theorem maxAirDegree_map_lowerPoly (ps : List (Circuit.ArithExpr F)) :
    maxAirDegree (ps.map MultiStarkSpec.lowerPoly) = ArithExpr.maxDegree ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.map_cons, maxAirDegree_cons, lowerPoly_degree, maxDegree_cons, ih]

private theorem maxAirDegree_flatMap_const {α : Type} (g : α → List (MultiStarkSpec.AirExpr F))
    (d : Nat) :
    ∀ (xs : List α), xs ≠ [] → (∀ x ∈ xs, maxAirDegree (g x) = d) →
      maxAirDegree (xs.flatMap g) = d
  | [], hne, _ => absurd rfl hne
  | [x], _, hg => by simpa using hg x List.mem_cons_self
  | x :: y :: rest, _, hg => by
      have hx := hg x List.mem_cons_self
      have htail := maxAirDegree_flatMap_const g d (y :: rest) (List.cons_ne_nil _ _)
        (fun z hz => hg z (List.mem_cons_of_mem x hz))
      rw [List.flatMap_cons, maxAirDegree_append, hx, htail, Nat.max_self]

private theorem maxAirDegree_map_const {α : Type} (g : α → MultiStarkSpec.AirExpr F) (d : Nat) :
    ∀ (xs : List α), xs ≠ [] → (∀ x ∈ xs, (g x).degree = d) →
      maxAirDegree (xs.map g) = d
  | [], hne, _ => absurd rfl hne
  | [x], _, hg => by
      have hx := hg x List.mem_cons_self
      simp [maxAirDegree, hx]
  | x :: y :: rest, _, hg => by
      have hx := hg x List.mem_cons_self
      have htail := maxAirDegree_map_const g d (y :: rest) (List.cons_ne_nil _ _)
        (fun z hz => hg z (List.mem_cons_of_mem x hz))
      rw [List.map_cons, maxAirDegree_cons, hx, htail, Nat.max_self]

/-- Lower a `K`-lane horizontally vectorized activated chip (`chip = Activation.compile src`,
with per-lane activation selector at `j * chip.numVars + activationCol` and per-lane
multiplicity column at `K * chip.numVars + j`) into a Multi-STARK `CircuitInput`.
Falls back to `MultiStarkSpec.lowerSingleChip` when `K ≤ 1`. -/
def lowerVectorizedChip [Field F] (callableId : String → Nat)
    (chip : Circuit.Chip F) (activationCol K : Nat) : MultiStarkSpec.CircuitInput F :=
  if K ≤ 1 then
    MultiStarkSpec.lowerSingleChip callableId chip activationCol
  else
    let w := chip.numVars
    let multBase := K * w
    let laneConstraints : List (MultiStarkSpec.AirExpr F) :=
      (List.range K).flatMap fun j =>
        chip.constraints.map fun p => MultiStarkSpec.lowerPoly (shiftExpr (j * w) p)
    let paddingConstraints : List (MultiStarkSpec.AirExpr F) :=
      (List.range K).map fun j =>
        .mul (.sub (.const (1 : F)) (.main (j * w + activationCol))) (.main (multBase + j))
    let receiveLookups : List (MultiStarkSpec.AirLookup F) :=
      (List.range K).map fun j =>
        let off := j * w
        let args : List (MultiStarkSpec.AirExpr F) :=
          [.const (MultiStarkSpec.callTag : F), .const (callableId chip.name : F)] ++
            (chip.inputs.flatMap WireValue.words).map (fun v => MultiStarkSpec.AirExpr.main (off + v)) ++
            chip.output.words.map (fun p => MultiStarkSpec.lowerPoly (shiftExpr off p))
        MultiStarkSpec.AirLookup.pull (.main (multBase + j)) args
    let sendLookups : List (MultiStarkSpec.AirLookup F) :=
      (List.range K).flatMap fun j =>
        let off := j * w
        chip.sends.map fun send =>
          let args : List (MultiStarkSpec.AirExpr F) :=
            [.const (MultiStarkSpec.callTag : F), .const (callableId send.channel : F)] ++
              (send.args.flatMap WireValue.words).map (fun p => MultiStarkSpec.lowerPoly (shiftExpr off p)) ++
              send.result.words.map (fun v => MultiStarkSpec.AirExpr.main (off + v))
          MultiStarkSpec.AirLookup.push (MultiStarkSpec.lowerPoly (shiftExpr off send.enable)) args
    let romLookups : List (MultiStarkSpec.AirLookup F) :=
      (List.range K).flatMap fun j =>
        let off := j * w
        chip.memory.map fun cell => MultiStarkSpec.lowerRomAccess (shiftMemory off cell)
    { name := chip.name
      mainWidth := K * (w + 1)
      constraints := laneConstraints ++ paddingConstraints
      lookups := receiveLookups ++ sendLookups ++ romLookups
      lookupGroupSize := 1 }

/-- At `K = 1`, `lowerVectorizedChip` agrees identically with `MultiStarkSpec.lowerSingleChip`. -/
theorem lowerVectorizedChip_one [Field F] (callableId : String → Nat)
    (chip : Circuit.Chip F) (activationCol : Nat) :
    lowerVectorizedChip callableId chip activationCol 1 =
      MultiStarkSpec.lowerSingleChip callableId chip activationCol := by
  simp [lowerVectorizedChip]

/-- Main-trace column width of `lowerVectorizedChip`: exact `K * (chip.numVars + 1)` for `1 ≤ K`. -/
theorem lowerVectorizedChip_mainWidth [Field F] (callableId : String → Nat)
    (chip : Circuit.Chip F) (activationCol : Nat) {K : Nat} (hK : 1 ≤ K) :
    (lowerVectorizedChip callableId chip activationCol K).mainWidth = K * (chip.numVars + 1) := by
  unfold lowerVectorizedChip
  split_ifs with h1
  · have hEq : K = 1 := by omega
    subst hEq
    simp [MultiStarkSpec.lowerSingleChip]
  · rfl

/-- Lookup count of `lowerVectorizedChip`: exact `K * (1 + sends + memory)` for `1 ≤ K`. -/
theorem lowerVectorizedChip_lookups_length [Field F] (callableId : String → Nat)
    (chip : Circuit.Chip F) (activationCol : Nat) {K : Nat} (hK : 1 ≤ K) :
    (lowerVectorizedChip callableId chip activationCol K).lookups.length =
      K * (1 + chip.sends.length + chip.memory.length) := by
  unfold lowerVectorizedChip
  split_ifs with h1
  · have hEq : K = 1 := by omega
    subst hEq
    simp [MultiStarkSpec.lowerSingleChip]
    omega
  · simp only [List.length_append, List.length_map, List.length_flatMap, List.length_range]
    rw [sum_map_const, sum_map_const, List.length_range]
    ring

/-- **Zero AIR Constraint-Degree Increase (`lowerVectorizedChip_maxAirDegree`):**
for any `K ≥ 1`, horizontal `K`-lane lowering preserves the exact maximum AIR constraint degree
of `MultiStarkSpec.lowerSingleChip`. -/
theorem lowerVectorizedChip_maxAirDegree [Field F] (callableId : String → Nat)
    (chip : Circuit.Chip F) (activationCol : Nat) {K : Nat} (hK : 1 ≤ K) :
    maxAirDegree (lowerVectorizedChip callableId chip activationCol K).constraints =
      maxAirDegree (MultiStarkSpec.lowerSingleChip callableId chip activationCol).constraints := by
  unfold lowerVectorizedChip
  split_ifs with h1
  · rfl
  · have hne : List.range K ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp at hlen
      omega
    have hlane :
        maxAirDegree ((List.range K).flatMap fun j =>
          chip.constraints.map fun p => MultiStarkSpec.lowerPoly (shiftExpr (j * chip.numVars) p)) =
        ArithExpr.maxDegree chip.constraints := by
      apply maxAirDegree_flatMap_const _ (ArithExpr.maxDegree chip.constraints) (List.range K) hne
      intro j _
      have hcomp :
          (chip.constraints.map fun p => MultiStarkSpec.lowerPoly (shiftExpr (j * chip.numVars) p)) =
            (chip.constraints.map (shiftExpr (j * chip.numVars))).map MultiStarkSpec.lowerPoly := by
        rw [List.map_map]; rfl
      rw [hcomp, maxAirDegree_map_lowerPoly, maxDegree_map_shift]
    have hpad :
        maxAirDegree ((List.range K).map fun j =>
          MultiStarkSpec.AirExpr.mul
            (.sub (.const (1 : F)) (.main (j * chip.numVars + activationCol)))
            (.main (K * chip.numVars + j))) = 2 := by
      apply maxAirDegree_map_const _ 2 (List.range K) hne
      intro j _
      simp [MultiStarkSpec.AirExpr.degree]
    have hsingle :
        maxAirDegree (MultiStarkSpec.lowerSingleChip callableId chip activationCol).constraints =
          max (ArithExpr.maxDegree chip.constraints) 2 := by
      unfold MultiStarkSpec.lowerSingleChip
      dsimp only
      rw [maxAirDegree_append, maxAirDegree_map_lowerPoly]
      simp [maxAirDegree, MultiStarkSpec.AirExpr.degree]
    dsimp only
    rw [maxAirDegree_append, hlane, hpad, hsingle]

private theorem arithExpr_denote_congr_inBounds [Field F] (n : Nat) {a b : Nat → F}
    (hagree : ∀ i < n, a i = b i) :
    ∀ (p : Circuit.ArithExpr F), p.inBounds n = true → p.denote a = p.denote b
  | .const _, _ => rfl
  | .var i, hi => by
      simp only [Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hi
      exact hagree i hi
  | .add p q, hpq => by
      simp only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hpq
      simp only [Scalar.Circuit.ArithExpr.denote,
        arithExpr_denote_congr_inBounds n hagree p hpq.1,
        arithExpr_denote_congr_inBounds n hagree q hpq.2]
  | .sub p q, hpq => by
      simp only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hpq
      simp only [Scalar.Circuit.ArithExpr.denote,
        arithExpr_denote_congr_inBounds n hagree p hpq.1,
        arithExpr_denote_congr_inBounds n hagree q hpq.2]
  | .mul p q, hpq => by
      simp only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hpq
      simp only [Scalar.Circuit.ArithExpr.denote,
        arithExpr_denote_congr_inBounds n hagree p hpq.1,
        arithExpr_denote_congr_inBounds n hagree q hpq.2]

private theorem take_drop_take_lane {α : Type} (xs : List α) {W K j : Nat}
    (hj : j < K) (hlen : K * W ≤ xs.length) :
    ((xs.take (K * W)).drop (j * W)).take W = (xs.drop (j * W)).take W := by
  have hbound : j * W + W ≤ K * W := by
    have : (j + 1) * W ≤ K * W := Nat.mul_le_mul_right W hj
    simpa [Nat.add_mul] using this
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    omega
  · intro i _ _
    simp only [List.getElem_take, List.getElem_drop]

/-- **Multi-STARK Vectorized Row Soundness (`lowerVectorizedChip_row_sound`):**
if a Multi-STARK main row `fullValues` (length `K * (act.numVars + 1)`, where
`act = Activation.compile src`) satisfies every constraint of
`lowerVectorizedChip callableId act src.numVars K` and every active ROM lookup in every lane
lies in `rom`, then for **every lane `j < K`**:
1. If lane `j`'s activation selector is `0`, its multiplicity `fullValues[K * act.numVars + j]` is `0`.
2. Lane `j`'s sliced row passes `act.checkRow rom laneRow = .ok (act.receive laneRow, act.premises laneRow)`. -/
theorem lowerVectorizedChip_row_sound [Field F] [DecidableEq F] (callableId : String → Nat)
    (src : Circuit.Chip F) (rom : WireROM F) {K : Nat} (hK : 1 ≤ K)
    (fullValues : List F)
    (hlen : fullValues.length = K * ((Activation.compile src).numVars + 1))
    (hformed : (Activation.compile src).wellFormed = true)
    (hcons : MultiStarkSpec.RowConstraintsZero
      (lowerVectorizedChip callableId (Activation.compile src) src.numVars K)
      (fun i => fullValues.getD i 0))
    (hrom : ∀ j < K, ∀ cell ∈ (Activation.compile src).memory,
      cell.enable.denote (sliceAssign (j * (Activation.compile src).numVars)
        (fun i => fullValues.getD i 0)) = 1 →
        (cell.address.denote (sliceAssign (j * (Activation.compile src).numVars)
          (fun i => fullValues.getD i 0)),
         cell.value.map (Circuit.ArithExpr.denote (sliceAssign (j * (Activation.compile src).numVars)
          (fun i => fullValues.getD i 0)))) ∈ rom.entries) :
    let act := Activation.compile src
    let physRow : Circuit.Row F := ⟨src.name, fullValues.take (K * act.numVars)⟩
    ∀ j < K,
      let laneRow : Circuit.Row F := unpackLaneRow src.name act.numVars physRow j
      let mult := fullValues.getD (K * act.numVars + j) 0
      (laneRow.assignment src.numVars = 0 → mult = 0) ∧
      act.checkRow rom laneRow = .ok (act.receive laneRow, act.premises laneRow) := by
  intro act physRow j hj
  by_cases hK1 : K ≤ 1
  · have hEq : K = 1 := by omega
    subst hEq
    have hj0 : j = 0 := by omega
    subst hj0
    have hcons1 : MultiStarkSpec.RowConstraintsZero
        (MultiStarkSpec.lowerSingleChip callableId act src.numVars)
        (fun i => fullValues.getD i 0) := by
      simpa [lowerVectorizedChip_one] using hcons
    have hlen1 : fullValues.length = act.numVars + 1 := by simpa using hlen
    have hrom1 : ∀ cell ∈ act.memory,
        cell.enable.denote (fun i => fullValues.getD i 0) = 1 →
          (cell.address.denote (fun i => fullValues.getD i 0),
           cell.value.map (Circuit.ArithExpr.denote (fun i => fullValues.getD i 0))) ∈ rom.entries := by
      intro cell hcell hen
      have h0 := hrom 0 (by omega) cell hcell
      have hsl : sliceAssign (0 * act.numVars) (fun i => fullValues.getD i 0) =
          fun i => fullValues.getD i 0 := by
        funext i; simp [sliceAssign]
      rw [hsl] at h0
      exact h0 hen
    have hbase := MultiStarkSpec.lowerSingleChip_row_sound callableId src rom fullValues
      hlen1 hformed hcons1 hrom1
    have hlaneEq : unpackLaneRow src.name act.numVars physRow 0 =
        (⟨src.name, fullValues.take act.numVars⟩ : Circuit.Row F) := by
      unfold unpackLaneRow physRow
      simp [List.take_take]
    simpa [hlaneEq] using hbase
  · set W := act.numVars
    have hKWle : K * W ≤ fullValues.length := by
      rw [hlen]
      exact Nat.mul_le_mul_left K (Nat.le_succ W)
    have hbound : j * W + W ≤ K * W := by
      have : (j + 1) * W ≤ K * W := Nat.mul_le_mul_right W hj
      simpa [Nat.add_mul] using this
    set lanePrefix : List F := (fullValues.drop (j * W)).take W
    have hprefLen : lanePrefix.length = W := by
      simp only [lanePrefix, List.length_take, List.length_drop]
      omega
    set laneFull : List F := lanePrefix ++ [fullValues.getD (K * W + j) 0]
    have hlaneFullLen : laneFull.length = W + 1 := by
      simp [laneFull, hprefLen]
    have hlaneTake : laneFull.take W = lanePrefix := by
      change (lanePrefix ++ [fullValues.getD (K * W + j) 0]).take W = lanePrefix
      rw [List.take_append_of_le_length (le_of_eq hprefLen.symm),
        List.take_of_length_le (le_of_eq hprefLen)]
    have hlaneGetLt : ∀ i < W, laneFull.getD i 0 = fullValues.getD (j * W + i) 0 := by
      intro i hi
      have hiPref : i < lanePrefix.length := by rw [hprefLen]; exact hi
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      change ((lanePrefix ++ [fullValues.getD (K * W + j) 0])[i]?).getD 0 = _
      rw [List.getElem?_append_left hiPref]
      simp only [lanePrefix, List.getElem?_take_of_lt hi, List.getElem?_drop]
    have hlaneGetW : laneFull.getD W 0 = fullValues.getD (K * W + j) 0 := by
      have hge : lanePrefix.length ≤ W := le_of_eq hprefLen
      rw [List.getD_eq_getElem?_getD]
      change ((lanePrefix ++ [fullValues.getD (K * W + j) 0])[W]?).getD 0 = _
      rw [List.getElem?_append_right hge, hprefLen, Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
    have hformed' := hformed
    simp only [Circuit.Chip.wellFormed, Bool.and_eq_true, List.all_eq_true] at hformed'
    obtain ⟨⟨⟨⟨_, _⟩, hconsB⟩, _⟩, hmemB⟩ := hformed'
    have hlaneCons : MultiStarkSpec.RowConstraintsZero
        (MultiStarkSpec.lowerSingleChip callableId act src.numVars)
        (fun i => laneFull.getD i 0) := by
      intro e he
      unfold MultiStarkSpec.lowerSingleChip at he
      dsimp only at he
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
        rw [MultiStarkSpec.eval_lowerPoly]
        rw [arithExpr_denote_congr_inBounds W
          (fun i hi => hlaneGetLt i hi) p (hconsB p hp)]
        have hmemVec : MultiStarkSpec.lowerPoly (shiftExpr (j * W) p) ∈
            (lowerVectorizedChip callableId act src.numVars K).constraints := by
          unfold lowerVectorizedChip
          simp only [hK1, ↓reduceIte]
          apply List.mem_append_left
          exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
        have hz := hcons _ hmemVec
        rw [MultiStarkSpec.eval_lowerPoly, shiftExpr_denote] at hz
        exact hz
      · simp only [List.mem_singleton] at h2
        subst h2
        have hsrcLt : src.numVars < W := by simp [W, act, Activation.compile]
        have hmemPad : MultiStarkSpec.AirExpr.mul
            (.sub (.const (1 : F)) (.main (j * W + src.numVars))) (.main (K * W + j)) ∈
            (lowerVectorizedChip callableId act src.numVars K).constraints := by
          unfold lowerVectorizedChip
          simp only [hK1, ↓reduceIte]
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
        have hz := hcons _ hmemPad
        simp only [MultiStarkSpec.AirExpr.eval] at hz ⊢
        change (1 - laneFull.getD src.numVars 0) * laneFull.getD W 0 = 0
        rw [hlaneGetLt src.numVars hsrcLt, hlaneGetW]
        exact hz
    have hlaneAgree : ∀ i < W, (fun k => laneFull.getD k 0) i =
        sliceAssign (j * W) (fun k => fullValues.getD k 0) i :=
      fun i hi => hlaneGetLt i hi
    have hlaneRom : ∀ cell ∈ act.memory,
        cell.enable.denote (fun i => laneFull.getD i 0) = 1 →
          (cell.address.denote (fun i => laneFull.getD i 0),
           cell.value.map (Circuit.ArithExpr.denote (fun i => laneFull.getD i 0))) ∈ rom.entries := by
      intro cell hcell hen
      have hcb := hmemB cell hcell
      simp only [Circuit.MemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hcb
      obtain ⟨⟨haddrB, henabB⟩, hvalB⟩ := hcb
      have hen' : cell.enable.denote (sliceAssign (j * W) (fun i => fullValues.getD i 0)) = 1 := by
        rw [← arithExpr_denote_congr_inBounds W hlaneAgree cell.enable henabB]
        exact hen
      have haddr : cell.address.denote (fun i => laneFull.getD i 0) =
          cell.address.denote (sliceAssign (j * W) (fun i => fullValues.getD i 0)) :=
        arithExpr_denote_congr_inBounds W hlaneAgree cell.address haddrB
      have hval : cell.value.map (Circuit.ArithExpr.denote (fun i => laneFull.getD i 0)) =
          cell.value.map (Circuit.ArithExpr.denote (sliceAssign (j * W) (fun i => fullValues.getD i 0))) := by
        rcases cell with ⟨addr, ⟨ty, ws⟩, en⟩
        simp only [WireValue.map, WireValue.mk.injEq, true_and]
        apply List.map_congr_left
        intro w hw
        exact arithExpr_denote_congr_inBounds W hlaneAgree w (hvalB w hw)
      rw [haddr, hval]
      exact hrom j hj cell hcell hen'
    have hbase :
        ((⟨src.name, laneFull.take W⟩ : Circuit.Row F).assignment src.numVars = 0 →
          laneFull.getD W 0 = 0) ∧
        act.checkRow rom ⟨src.name, laneFull.take W⟩ =
          .ok (act.receive ⟨src.name, laneFull.take W⟩, act.premises ⟨src.name, laneFull.take W⟩) :=
      MultiStarkSpec.lowerSingleChip_row_sound callableId src rom laneFull
        hlaneFullLen hformed hlaneCons hlaneRom
    have hrowEq : unpackLaneRow src.name W physRow j = ⟨src.name, laneFull.take W⟩ := by
      unfold unpackLaneRow physRow
      dsimp only
      rw [hlaneTake, take_drop_take_lane fullValues hj hKWle]
    dsimp only
    change ((unpackLaneRow src.name W physRow j).assignment src.numVars = 0 →
        fullValues.getD (K * W + j) 0 = 0) ∧
      act.checkRow rom (unpackLaneRow src.name W physRow j) =
        .ok (act.receive (unpackLaneRow src.name W physRow j),
             act.premises (unpackLaneRow src.name W physRow j))
    rw [hrowEq, ← hlaneGetW]
    exact hbase

/-- Lane `j`'s view of a `K`-lane vectorized Multi-STARK main row: columns `[0, W)` read
lane `j`'s slice `j * W + i`, column `W` reads lane `j`'s multiplicity `K * W + j`. -/
def vecLaneMainRow [Zero F] (W K j : Nat) (fullRow : Nat → F) : Nat → F :=
  fun i => if i < W then fullRow (j * W + i) else if i = W then fullRow (K * W + j) else 0

private theorem ungroupedLogUpSum_flatMap {α E : Type} [Field E]
    (f : α → List (E × E)) (xs : List α) :
    MultiStarkSpec.ungroupedLogUpSum (xs.flatMap f) =
      (xs.map fun x => MultiStarkSpec.ungroupedLogUpSum (f x)).sum := by
  induction xs with
  | nil => simp [MultiStarkSpec.ungroupedLogUpSum]
  | cons x rest ih =>
      rw [List.flatMap_cons, MultiStarkSpec.ungroupedLogUpSum_append, List.map_cons,
        List.sum_cons, ih]

private theorem sum_map_add {α E : Type} [AddCommMonoid E] (f g : α → E) (xs : List α) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ac_rfl

/-- **Exact Per-Lane LogUp Rational-Sum Decomposition (`lowerVectorizedChip_logup_sum_eq`):**
over any field `E` with embedding `embed : F → E` and challenges `β, γ : E`, the ungrouped
LogUp rational sum of `lowerVectorizedChip callableId chip activationCol K` on `fullRow`
equals the exact sum over `j ∈ 0 .. K - 1` of `MultiStarkSpec.lowerSingleChip` evaluated on
lane `j`'s view `vecLaneMainRow chip.numVars K j fullRow`. Composes directly with
`MultiStarkSpec.retune_logup_equiv`. -/
theorem lowerVectorizedChip_logup_sum_eq {E : Type} [Field F] [Field E]
    (embed : F → E) (β γ : E)
    (callableId : String → Nat) (chip : Circuit.Chip F) (activationCol : Nat)
    {K : Nat} (hK : 1 ≤ K) (hwf : chip.wellFormed = true)
    (fullRow nextRow prepRow : Nat → F) (isFirst isLast isTrans : F) :
    MultiStarkSpec.ungroupedLogUpSum
      ((lowerVectorizedChip callableId chip activationCol K).lookups.map
        (MultiStarkSpec.evalLookup embed β γ fullRow nextRow prepRow isFirst isLast isTrans)) =
    ((List.range K).map fun j =>
      MultiStarkSpec.ungroupedLogUpSum
        ((MultiStarkSpec.lowerSingleChip callableId chip activationCol).lookups.map
          (MultiStarkSpec.evalLookup embed β γ
            (vecLaneMainRow chip.numVars K j fullRow) nextRow prepRow isFirst isLast isTrans))).sum := by
  have hwf' := hwf
  simp only [Circuit.Chip.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf'
  obtain ⟨⟨⟨⟨hinB, houtB⟩, _⟩, hsendB⟩, hmemB⟩ := hwf'
  have hagree : ∀ (j : Nat) (i : Nat), i < chip.numVars →
      sliceAssign (j * chip.numVars) fullRow i = vecLaneMainRow chip.numVars K j fullRow i := by
    intro j i hi
    simp [sliceAssign, vecLaneMainRow, hi]
  have hevalShift : ∀ (j : Nat) (p : Circuit.ArithExpr F), p.inBounds chip.numVars = true →
      (MultiStarkSpec.lowerPoly (shiftExpr (j * chip.numVars) p)).eval fullRow nextRow prepRow isFirst isLast isTrans =
      (MultiStarkSpec.lowerPoly p).eval (vecLaneMainRow chip.numVars K j fullRow) nextRow prepRow isFirst isLast isTrans := by
    intro j p hp
    rw [MultiStarkSpec.eval_lowerPoly, MultiStarkSpec.eval_lowerPoly, shiftExpr_denote]
    exact arithExpr_denote_congr_inBounds chip.numVars (hagree j) p hp
  by_cases hK1 : K ≤ 1
  · have hEq : K = 1 := by omega
    subst hEq
    rw [lowerVectorizedChip_one]
    simp only [List.range_one, List.map_singleton, List.sum_singleton]
    have heval0 : ∀ (p : Circuit.ArithExpr F), p.inBounds chip.numVars = true →
        (MultiStarkSpec.lowerPoly p).eval fullRow nextRow prepRow isFirst isLast isTrans =
        (MultiStarkSpec.lowerPoly p).eval (vecLaneMainRow chip.numVars 1 0 fullRow) nextRow prepRow isFirst isLast isTrans := by
      intro p hp
      have h0 := hevalShift 0 p hp
      rw [Nat.zero_mul, shiftExpr_zero] at h0
      exact h0
    congr 1
    apply List.map_congr_left
    intro l hl
    unfold MultiStarkSpec.lowerSingleChip at hl
    dsimp only at hl
    rcases List.mem_cons.mp hl with rfl | hlTail
    · unfold MultiStarkSpec.evalLookup MultiStarkSpec.AirLookup.pull
      dsimp only
      congr 1
      · simp [MultiStarkSpec.AirExpr.eval, vecLaneMainRow]
      · congr 1
        simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
        congr 1
        · congr 1
          apply List.map_congr_left
          intro v hv
          have hvLt : v < chip.numVars := hinB v hv
          simp [MultiStarkSpec.AirExpr.eval, vecLaneMainRow, hvLt]
        · apply List.map_congr_left
          intro p hp
          exact congrArg embed (heval0 p (houtB p hp))
    · rcases List.mem_append.mp hlTail with hs | hm
      · obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hs
        have hsb := hsendB s hsMem
        simp only [Circuit.Send.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsb
        unfold MultiStarkSpec.evalLookup MultiStarkSpec.AirLookup.push
        dsimp only
        congr 1
        · exact congrArg embed (heval0 s.enable hsb.1.2)
        · congr 1
          simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
          congr 1
          · congr 1
            apply List.map_congr_left
            intro p hp
            exact congrArg embed (heval0 p (hsb.2 p hp))
          · apply List.map_congr_left
            intro v hv
            have hvLt : v < chip.numVars := hsb.1.1 v hv
            simp [MultiStarkSpec.AirExpr.eval, vecLaneMainRow, hvLt]
      · obtain ⟨cell, hmMem, rfl⟩ := List.mem_map.mp hm
        have hmb := hmemB cell hmMem
        simp only [Circuit.MemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hmb
        unfold MultiStarkSpec.lowerRomAccess MultiStarkSpec.evalLookup MultiStarkSpec.AirLookup.push
        dsimp only
        congr 1
        · exact congrArg embed (heval0 cell.enable hmb.1.2)
        · congr 1
          simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
          congr 1
          · exact congrArg
              (fun x => [embed (MultiStarkSpec.romTag : F),
                embed (cell.value.words.length : F), embed x])
              (heval0 cell.address hmb.1.1)
          · apply List.map_congr_left
            intro p hp
            exact congrArg embed (heval0 p (hmb.2 p hp))
  · unfold lowerVectorizedChip
    simp only [hK1, ↓reduceIte]
    rw [List.map_append, List.map_append, MultiStarkSpec.ungroupedLogUpSum_append,
      MultiStarkSpec.ungroupedLogUpSum_append]
    have hrecv :
        MultiStarkSpec.ungroupedLogUpSum
          (((List.range K).map fun j =>
            MultiStarkSpec.AirLookup.pull (.main (K * chip.numVars + j))
              ([.const (MultiStarkSpec.callTag : F), .const (callableId chip.name : F)] ++
                (chip.inputs.flatMap WireValue.words).map (fun v => MultiStarkSpec.AirExpr.main (j * chip.numVars + v)) ++
                chip.output.words.map (fun p => MultiStarkSpec.lowerPoly (shiftExpr (j * chip.numVars) p)))).map
            (MultiStarkSpec.evalLookup embed β γ fullRow nextRow prepRow isFirst isLast isTrans)) =
        ((List.range K).map fun j =>
          MultiStarkSpec.ungroupedLogUpSum
            [MultiStarkSpec.evalLookup embed β γ (vecLaneMainRow chip.numVars K j fullRow)
              nextRow prepRow isFirst isLast isTrans
              (MultiStarkSpec.AirLookup.pull (.main chip.numVars)
                ([.const (MultiStarkSpec.callTag : F), .const (callableId chip.name : F)] ++
                  (chip.inputs.flatMap WireValue.words).map MultiStarkSpec.AirExpr.main ++
                  chip.output.words.map MultiStarkSpec.lowerPoly))]).sum := by
      unfold MultiStarkSpec.ungroupedLogUpSum
      rw [List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      have heq :
          MultiStarkSpec.evalLookup embed β γ fullRow nextRow prepRow isFirst isLast isTrans
            (MultiStarkSpec.AirLookup.pull (.main (K * chip.numVars + j))
              ([.const (MultiStarkSpec.callTag : F), .const (callableId chip.name : F)] ++
                (chip.inputs.flatMap WireValue.words).map (fun v => MultiStarkSpec.AirExpr.main (j * chip.numVars + v)) ++
                chip.output.words.map (fun p => MultiStarkSpec.lowerPoly (shiftExpr (j * chip.numVars) p)))) =
          MultiStarkSpec.evalLookup embed β γ (vecLaneMainRow chip.numVars K j fullRow)
            nextRow prepRow isFirst isLast isTrans
            (MultiStarkSpec.AirLookup.pull (.main chip.numVars)
              ([.const (MultiStarkSpec.callTag : F), .const (callableId chip.name : F)] ++
                (chip.inputs.flatMap WireValue.words).map MultiStarkSpec.AirExpr.main ++
                chip.output.words.map MultiStarkSpec.lowerPoly)) := by
        unfold MultiStarkSpec.evalLookup MultiStarkSpec.AirLookup.pull
        dsimp only
        congr 1
        · simp [MultiStarkSpec.AirExpr.eval, vecLaneMainRow]
        · congr 1
          simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
          congr 1
          · congr 1
            apply List.map_congr_left
            intro v hv
            have hvLt : v < chip.numVars := hinB v hv
            simp [MultiStarkSpec.AirExpr.eval, vecLaneMainRow, hvLt]
          · apply List.map_congr_left
            intro p hp
            exact congrArg embed (hevalShift j p (houtB p hp))
      simp only [Function.comp_apply, List.map_singleton, List.sum_singleton, heq]
    have hsends :
        MultiStarkSpec.ungroupedLogUpSum
          (((List.range K).flatMap fun j =>
            chip.sends.map fun send =>
              MultiStarkSpec.AirLookup.push (MultiStarkSpec.lowerPoly (shiftExpr (j * chip.numVars) send.enable))
                ([.const (MultiStarkSpec.callTag : F), .const (callableId send.channel : F)] ++
                  (send.args.flatMap WireValue.words).map (fun p => MultiStarkSpec.lowerPoly (shiftExpr (j * chip.numVars) p)) ++
                  send.result.words.map (fun v => MultiStarkSpec.AirExpr.main (j * chip.numVars + v)))).map
            (MultiStarkSpec.evalLookup embed β γ fullRow nextRow prepRow isFirst isLast isTrans)) =
        ((List.range K).map fun j =>
          MultiStarkSpec.ungroupedLogUpSum
            ((chip.sends.map fun send =>
              MultiStarkSpec.AirLookup.push (MultiStarkSpec.lowerPoly send.enable)
                ([.const (MultiStarkSpec.callTag : F), .const (callableId send.channel : F)] ++
                  (send.args.flatMap WireValue.words).map MultiStarkSpec.lowerPoly ++
                  send.result.words.map MultiStarkSpec.AirExpr.main)).map
              (MultiStarkSpec.evalLookup embed β γ (vecLaneMainRow chip.numVars K j fullRow)
                nextRow prepRow isFirst isLast isTrans))).sum := by
      rw [List.map_flatMap, ungroupedLogUpSum_flatMap]
      congr 1
      apply List.map_congr_left
      intro j _
      congr 1
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro s hsMem
      have hsb := hsendB s hsMem
      simp only [Circuit.Send.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsb
      simp only [Function.comp_apply]
      unfold MultiStarkSpec.evalLookup MultiStarkSpec.AirLookup.push
      dsimp only
      congr 1
      · exact congrArg embed (hevalShift j s.enable hsb.1.2)
      · congr 1
        simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
        congr 1
        · congr 1
          apply List.map_congr_left
          intro p hp
          exact congrArg embed (hevalShift j p (hsb.2 p hp))
        · apply List.map_congr_left
          intro v hv
          have hvLt : v < chip.numVars := hsb.1.1 v hv
          simp [MultiStarkSpec.AirExpr.eval, vecLaneMainRow, hvLt]
    have hroms :
        MultiStarkSpec.ungroupedLogUpSum
          (((List.range K).flatMap fun j =>
            chip.memory.map fun cell => MultiStarkSpec.lowerRomAccess (shiftMemory (j * chip.numVars) cell)).map
            (MultiStarkSpec.evalLookup embed β γ fullRow nextRow prepRow isFirst isLast isTrans)) =
        ((List.range K).map fun j =>
          MultiStarkSpec.ungroupedLogUpSum
            ((chip.memory.map MultiStarkSpec.lowerRomAccess).map
              (MultiStarkSpec.evalLookup embed β γ (vecLaneMainRow chip.numVars K j fullRow)
                nextRow prepRow isFirst isLast isTrans))).sum := by
      rw [List.map_flatMap, ungroupedLogUpSum_flatMap]
      congr 1
      apply List.map_congr_left
      intro j _
      congr 1
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro cell hmMem
      have hmb := hmemB cell hmMem
      simp only [Circuit.MemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hmb
      simp only [Function.comp_apply]
      unfold MultiStarkSpec.lowerRomAccess shiftMemory MultiStarkSpec.evalLookup
        MultiStarkSpec.AirLookup.push
      dsimp only
      have hwords : (cell.value.map (shiftExpr (j * chip.numVars))).words =
          cell.value.words.map (shiftExpr (j * chip.numVars)) := by
        cases cell.value; rfl
      rw [hwords, List.length_map]
      congr 1
      · exact congrArg embed (hevalShift j cell.enable hmb.1.2)
      · congr 1
        simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
        congr 1
        · exact congrArg
            (fun x => [embed (MultiStarkSpec.romTag : F),
              embed (cell.value.words.length : F), embed x])
            (hevalShift j cell.address hmb.1.1)
        · apply List.map_congr_left
          intro p hp
          exact congrArg embed (hevalShift j p (hmb.2 p hp))
    have hconsSum : ∀ (x : E × E) (xs : List (E × E)),
        MultiStarkSpec.ungroupedLogUpSum (x :: xs) =
          MultiStarkSpec.ungroupedLogUpSum [x] + MultiStarkSpec.ungroupedLogUpSum xs :=
      fun x xs => MultiStarkSpec.ungroupedLogUpSum_append [x] xs
    rw [hrecv, hsends, hroms, ← sum_map_add, ← sum_map_add]
    congr 1
    apply List.map_congr_left
    intro j _
    unfold MultiStarkSpec.lowerSingleChip
    dsimp only
    rw [List.map_append, List.map_cons, MultiStarkSpec.ungroupedLogUpSum_append]
    congr 1
    exact (hconsSum _ _).symm

end MultiStarkLowering

/-! ## 2. Certified `VectorizedPlan` Over `Grouping.Plan` & Depth Soundness -/

section VectorizedPlanSection

variable {F : Type} [Field F] [DecidableEq F]

/-- One horizontally vectorized ungrouped single chip in a `VectorizedPlan`.
`orig` is the unactivated chip from `Grouping.Plan.singles`; `vec` is the `lanes`-lane
horizontal replication of `Activation.compile orig` keeping `orig.name`. -/
structure VectorizedSingle (F : Type) [Field F] [DecidableEq F] where
  orig : Chip F
  lanes : Nat
  vec : Chip F := vectorizeChip (Activation.compile orig) lanes orig.name

/-- A certified vectorization overlay on top of a `Grouping.Plan`.
Every entry targets a distinct ungrouped single chip in `base.singles` with `lanes ≥ 2`. -/
structure VectorizedPlan {F : Type} [Field F] [DecidableEq F]
    (source : Circuit.System F) (id : String → Except String Nat) where
  base : Grouping.Plan source id
  entries : List (VectorizedSingle F) := []

variable {source : Circuit.System F} {id : String → Except String Nat}

/-- Look up the lane count of a single chip in `vplan` (`1` if unvectorized). -/
def VectorizedPlan.lanesOf (vplan : VectorizedPlan source id) (name : String) : Nat :=
  match vplan.entries.find? (·.orig.name == name) with
  | some e => e.lanes
  | none => 1

/-- Maximum horizontal vectorization lane factor `K` (`S7-02`): keeps every active circuit's
weighted logical row contribution `K * 2^ld ≤ 16 * 2^32 = 2^36` far below the Goldilocks
field modulus inside in-circuit `StarkVerifier::shard_rows` / `batch_rows` sums and matches
`crates/aiur/src/trace.rs::MAX_VECTORIZE_LANES`. -/
def maxVectorizeLanes : Nat := 16

/-- Fail-closed structural certificate for a `VectorizedPlan`:
1. All vectorized entry chip names are distinct.
2. Every entry's `orig` is the unique lookup hit in `base.singles`, `2 ≤ lanes ≤ maxVectorizeLanes`
   (`16`), `e.vec.name = e.orig.name`, `checkVectorize (Activation.compile e.orig) e.vec e.lanes = true`,
   `isZeroSilent (Activation.compile e.orig) = true`, and `e.orig.name` is not a group name or
   group member name. -/
def VectorizedPlan.checkValid (vplan : VectorizedPlan source id) : Bool :=
  decide ((vplan.entries.map (·.orig.name)).Nodup) &&
    vplan.entries.all fun e =>
      decide (2 ≤ e.lanes ∧ e.lanes ≤ maxVectorizeLanes) &&
        decide (vplan.base.singles.find? (·.name == e.orig.name) = some e.orig) &&
        decide (e.vec.name = e.orig.name) &&
        checkVectorize (Activation.compile e.orig) e.vec e.lanes &&
        isZeroSilent (Activation.compile e.orig) &&
        !(vplan.base.groups.any fun p =>
          p.checked.layout.name == e.orig.name ||
            p.sources.any (·.name == e.orig.name))

/-- Every entry of a certified `VectorizedPlan` has `2 ≤ e.lanes ≤ maxVectorizeLanes` (`16`). -/
theorem VectorizedPlan.lanes_bounds (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) {e : VectorizedSingle F} (he : e ∈ vplan.entries) :
    2 ≤ e.lanes ∧ e.lanes ≤ maxVectorizeLanes := by
  simp only [VectorizedPlan.checkValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hvalid
  exact (hvalid.2 e he).1.1.1.1.1

/-- Every entry of a certified `VectorizedPlan` satisfies `e.lanes ≤ maxVectorizeLanes` (`16`, `S7-02`). -/
theorem VectorizedPlan.lanes_le_max (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) {e : VectorizedSingle F} (he : e ∈ vplan.entries) :
    e.lanes ≤ maxVectorizeLanes :=
  (vplan.lanes_bounds hvalid he).2

/-- Every chip's effective lane factor in a certified `VectorizedPlan` is at most `maxVectorizeLanes` (`16`). -/
theorem VectorizedPlan.lanesOf_le_max (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) (name : String) :
    vplan.lanesOf name ≤ maxVectorizeLanes := by
  unfold VectorizedPlan.lanesOf
  cases hfind : vplan.entries.find? (·.orig.name == name) with
  | none => simp [maxVectorizeLanes]
  | some e => exact vplan.lanes_le_max hvalid (List.mem_of_find?_eq_some hfind)

/-- Fail-closed refusal of any `VectorizedPlan` containing an entry with `e.lanes > maxVectorizeLanes` (`S7-02`). -/
theorem VectorizedPlan.checkValid_rejects_gt_max (vplan : VectorizedPlan source id)
    {e : VectorizedSingle F} (he : e ∈ vplan.entries) (hgt : maxVectorizeLanes < e.lanes) :
    vplan.checkValid = false := by
  cases h : vplan.checkValid with
  | false => rfl
  | true =>
      have hle := vplan.lanes_le_max h he
      omega

/-- Build and certify a `VectorizedPlan` from an untrusted list of `(chipName, lanes)`
specifications, failing closed on any unknown, grouped, duplicate, ill-formed, `lanes < 2`, or
`lanes > maxVectorizeLanes` (`16`) specification. -/
def VectorizedPlan.build (base : Grouping.Plan source id)
    (specs : List (String × Nat)) : Except String (VectorizedPlan source id) := do
  let mut seen : List String := []
  let mut entriesRev : List (VectorizedSingle F) := []
  for (name, lanes) in specs do
    if seen.contains name then
      throw s!"duplicate vectorization specification for chip {name}"
    if lanes < 2 then
      throw s!"vectorization lane count for chip {name} must be at least 2 (got {lanes})"
    if lanes > maxVectorizeLanes then
      throw s!"vectorization lane count for chip {name} exceeds maximum {maxVectorizeLanes} (got {lanes})"
    let some orig := base.singles.find? (·.name == name)
      | throw s!"vectorization target {name} is not an ungrouped single chip"
    if base.groups.any (fun p => p.checked.layout.name == name || p.sources.any (·.name == name)) then
      throw s!"vectorization target {name} collides with a grouped circuit"
    let act := Activation.compile orig
    let vec := vectorizeChip act lanes orig.name
    unless checkVectorize act vec lanes do
      throw s!"vectorization certificate failed for chip {name} at K = {lanes}"
    unless isZeroSilent act do
      throw s!"activated chip {name} is not zero-silent"
    seen := name :: seen
    entriesRev := ⟨orig, lanes, vec⟩ :: entriesRev
  let vplan : VectorizedPlan source id := { base, entries := entriesRev.reverse }
  unless vplan.checkValid do
    throw "vectorized plan failed executable certificate check (VectorizedPlan.checkValid)"
  return vplan

/-- One physical row in a vectorized + grouped plan trace. -/
inductive VecPlanRow (F : Type) where
  /-- An unvectorized single-chip or grouped-layout weighted row (logical row weight 1). -/
  | scalar (weighted : WeightedRow F)
  /-- A `K`-lane vectorized single-chip physical row of width `K * (orig.numVars + 1)` paired
  with `K` per-lane integer multiplicities (`laneMults.length = K`). -/
  | vectorized (row : Row F) (laneMults : List Int)
  deriving Repr, BEq

/-- Logical row weight of one physical row for `MAX_BATCH_ROWS` accounting:
`1` for scalar/grouped rows, `e.lanes` for a `K`-lane vectorized single-chip row. -/
def VectorizedPlan.laneWeight (vplan : VectorizedPlan source id) : VecPlanRow F → Nat
  | .scalar _ => 1
  | .vectorized row _ => vplan.lanesOf row.chip

/-- Total weighted logical row count across a physical trace (matching `MAX_BATCH_ROWS`). -/
def VectorizedPlan.weightedRowCount (vplan : VectorizedPlan source id)
    (rows : List (VecPlanRow F)) : Nat :=
  (rows.map vplan.laneWeight).sum

/-- Check and weigh one lane `j` of a vectorized single chip `e`. -/
def weighVecLane (e : VectorizedSingle F) (row : Row F) (mult : Int) (j : Nat) :
    Except String (Option (RuleClaims (Message F) × Int)) :=
  let act := Activation.compile e.orig
  let laneRow := unpackLaneRow e.orig.name act.numVars row j
  if laneRow.assignment e.orig.numVars = 1 then
    .ok (some ((act.receive laneRow, act.premises laneRow), mult))
  else if mult = 0 then
    .ok none
  else
    .error s!"vectorized chip {e.orig.name}: inactive padding lane {j} provides a claim"

/-- Check and weigh one physical row of a `VectorizedPlan`, returning its list of active
weighted `(RuleClaims, Int)` entries (`0` or `1` for `.scalar`, `≤ K` for `.vectorized`). -/
def VectorizedPlan.weighRow (vplan : VectorizedPlan source id) (rom : WireROM F) :
    VecPlanRow F → Except String (List (RuleClaims (Message F) × Int))
  | .scalar w =>
      match vplan.base.weigh rom w with
      | .error err => .error err
      | .ok none => .ok []
      | .ok (some rule) => .ok [rule]
  | .vectorized row mults =>
      match vplan.entries.find? (·.orig.name == row.chip) with
      | none => .error s!"unknown vectorized chip {row.chip}"
      | some e =>
          if mults.length != e.lanes then
            .error s!"vectorized chip {e.orig.name}: expected {e.lanes} lane multiplicities, got {mults.length}"
          else
            match e.vec.checkRow rom row with
            | .error err => .error (reprStr err)
            | .ok _ =>
                match (List.range e.lanes).mapM (fun j => weighVecLane e row (mults.getD j 0) j) with
                | .error err => .error err
                | .ok laneOpts => .ok (Grouping.activeRules laneOpts)

/-- Weighted LogUp memo checker over a `VectorizedPlan`: verifies context, every physical row
(unvectorized single, grouped layout, or `K`-lane vectorized single), and exact integer LogUp
balance across all active lanes and scalar/grouped rows. -/
def VectorizedPlan.checkMemo (vplan : VectorizedPlan source id) (rom : WireROM F)
    (root : Message F) (rows : List (VecPlanRow F)) : Except String Unit :=
  match source.checkContext rom root with
  | .error err => .error (reprStr err)
  | .ok () =>
      match rows.mapM (vplan.weighRow rom) with
      | .error err => .error err
      | .ok rowRules =>
          if (Balance.accumulator (fun c => decide (source.MapClaim c)) root
              rowRules.flatten).isZero then
            .ok ()
          else
            .error "unbalanced lookup messages"

/-- Unpack one physical row into its underlying `Grouping.Plan` weighted rows (`1` for `.scalar`,
`e.lanes` for `.vectorized`). -/
def VectorizedPlan.liftRow (vplan : VectorizedPlan source id) :
    VecPlanRow F → List (WeightedRow F)
  | .scalar w => [w]
  | .vectorized row mults =>
      match vplan.entries.find? (·.orig.name == row.chip) with
      | none => []
      | some e =>
          let actW := (Activation.compile e.orig).numVars
          (List.range e.lanes).map fun j =>
            ⟨unpackLaneRow e.orig.name actW row j, mults.getD j 0⟩

/-- Lift a vectorized physical trace back to a standard `Grouping.Plan` weighted trace. -/
def VectorizedPlan.liftWeightedRows (vplan : VectorizedPlan source id)
    (rows : List (VecPlanRow F)) : List (WeightedRow F) :=
  rows.flatMap vplan.liftRow

/-- Every physical row unpacks to at most `vplan.laneWeight r` logical rows, so
`(vplan.liftWeightedRows rows).length ≤ vplan.weightedRowCount rows`. -/
theorem VectorizedPlan.liftWeightedRows_length_le (vplan : VectorizedPlan source id)
    (rows : List (VecPlanRow F)) :
    (vplan.liftWeightedRows rows).length ≤ vplan.weightedRowCount rows := by
  induction rows with
  | nil => simp [VectorizedPlan.liftWeightedRows, VectorizedPlan.weightedRowCount]
  | cons r rest ih =>
      simp only [VectorizedPlan.liftWeightedRows, VectorizedPlan.weightedRowCount,
        List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
      have hr : (vplan.liftRow r).length ≤ vplan.laneWeight r := by
        cases r with
        | scalar _ => simp [VectorizedPlan.liftRow, VectorizedPlan.laneWeight]
        | vectorized row _ =>
            simp only [VectorizedPlan.liftRow, VectorizedPlan.laneWeight, VectorizedPlan.lanesOf]
            cases vplan.entries.find? (·.orig.name == row.chip) with
            | none => simp
            | some _ => simp
      omega

private def optToList {α : Type} : Option α → List α
  | none => []
  | some a => [a]

private theorem mapM_cons_ok {ε α β : Type} {f : α → Except ε β} {x : α} {xs : List α} {out : List β} :
    (x :: xs).mapM f = .ok out ↔ ∃ b bs, f x = .ok b ∧ xs.mapM f = .ok bs ∧ out = b :: bs := by
  constructor
  · intro h
    rw [List.mapM_cons] at h
    cases hfx : f x with
    | error err => simp only [hfx, bind, Except.bind] at h; cases h
    | ok b =>
        simp only [hfx, bind, Except.bind] at h
        cases hxs : xs.mapM f with
        | error err => simp only [hxs] at h; cases h
        | ok bs =>
            simp only [hxs, pure, Except.pure, Except.ok.injEq] at h
            exact ⟨b, bs, rfl, rfl, h.symm⟩
  · rintro ⟨b, bs, hfx, hxs, rfl⟩
    rw [List.mapM_cons, hfx]
    simp only [bind, Except.bind, hxs, pure, Except.pure]

private theorem mapM_singleton_ok {ε α β : Type} {f : α → Except ε β} {x : α} {b : β}
    (h : f x = .ok b) : [x].mapM f = .ok [b] :=
  mapM_cons_ok.mpr ⟨b, [], h, rfl, rfl⟩

private theorem mapM_length_of_ok {ε α β : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h; rfl
  | cons x rest ih =>
      obtain ⟨_, bs, _, hrest, rfl⟩ := mapM_cons_ok.mp h
      simp [ih hrest]

private theorem mapM_append_ok {ε α β : Type} (f : α → Except ε β)
    {xs ys : List α} {ox oy : List β}
    (hx : xs.mapM f = .ok ox) (hy : ys.mapM f = .ok oy) :
    (xs ++ ys).mapM f = .ok (ox ++ oy) := by
  induction xs generalizing ox with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      simpa using hy
  | cons x rest ih =>
      obtain ⟨b, bs, hfx, hrest, rfl⟩ := mapM_cons_ok.mp hx
      rw [List.cons_append]
      exact mapM_cons_ok.mpr ⟨b, bs ++ oy, hfx, ih hrest, rfl⟩

private theorem activeRules_append {α : Type} (xs ys : List (Option α)) :
    Grouping.activeRules (xs ++ ys) = Grouping.activeRules xs ++ Grouping.activeRules ys := by
  unfold Grouping.activeRules
  exact List.filterMap_append

private theorem weighRow_liftRow_eq (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) (rom : WireROM F)
    (r : VecPlanRow F) {rules : List (RuleClaims (Message F) × Int)}
    (hweigh : vplan.weighRow rom r = .ok rules) :
    ∃ opts, (vplan.liftRow r).mapM (vplan.base.weigh rom) = .ok opts ∧
      Grouping.activeRules opts = rules := by
  have hv := hvalid
  simp only [VectorizedPlan.checkValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hv
  cases r with
  | scalar w =>
      unfold VectorizedPlan.weighRow at hweigh
      dsimp only at hweigh
      cases hw : vplan.base.weigh rom w with
      | error err => rw [hw] at hweigh; cases hweigh
      | ok opt =>
          simp only [hw] at hweigh
          cases opt with
          | none =>
              simp only [Except.ok.injEq] at hweigh
              subst hweigh
              exact ⟨[none], mapM_singleton_ok hw, rfl⟩
          | some rule =>
              simp only [Except.ok.injEq] at hweigh
              subst hweigh
              exact ⟨[some rule], mapM_singleton_ok hw, rfl⟩
  | vectorized row mults =>
      unfold VectorizedPlan.weighRow at hweigh
      dsimp only at hweigh
      cases hfind : vplan.entries.find? (·.orig.name == row.chip) with
      | none => rw [hfind] at hweigh; cases hweigh
      | some e =>
          simp only [hfind] at hweigh
          cases hlen : (mults.length != e.lanes) with
          | true => simp only [hlen, ↓reduceIte] at hweigh; cases hweigh
          | false =>
            simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hweigh
            cases hchk : e.vec.checkRow rom row with
            | error err => rw [hchk] at hweigh; cases hweigh
            | ok _ =>
                simp only [hchk] at hweigh
                cases hlanes : (List.range e.lanes).mapM
                    (fun j => weighVecLane e row (mults.getD j 0) j) with
                | error err => rw [hlanes] at hweigh; cases hweigh
                | ok laneOpts =>
                    rw [hlanes] at hweigh
                    simp only [Except.ok.injEq] at hweigh
                    subst hweigh
                    have heMem : e ∈ vplan.entries := List.mem_of_find?_eq_some hfind
                    obtain ⟨⟨⟨⟨⟨_, hsing⟩, _⟩, hvecChk⟩, _⟩, _⟩ := hv.2 e heMem
                    have hvecSpec := checkVectorize_spec hvecChk
                    have hvecValid : e.vec.ValidRow rom row := (Chip.checkRow_iff.mp hchk).1
                    have hrowLen : row.values.length = e.lanes * (Activation.compile e.orig).numVars := by
                      rw [← hvecSpec.numVarsEq]
                      exact hvecValid.2.1
                    have hlaneValid : ∀ j < e.lanes,
                        (Activation.compile e.orig).ValidRow rom
                          (unpackLaneRow e.orig.name (Activation.compile e.orig).numVars row j) :=
                      (validRow_vec_iff hvecChk rom hrowLen).mp hvecValid
                    refine ⟨laneOpts, ?_, rfl⟩
                    simp only [VectorizedPlan.liftRow, hfind]
                    have hmap : ∀ (js : List Nat) (opts : List (Option (RuleClaims (Message F) × Int))),
                        (∀ j ∈ js, j < e.lanes) →
                        js.mapM (fun j => weighVecLane e row (mults.getD j 0) j) = .ok opts →
                        (js.map fun j => (⟨unpackLaneRow e.orig.name (Activation.compile e.orig).numVars row j,
                          mults.getD j 0⟩ : WeightedRow F)).mapM (vplan.base.weigh rom) = .ok opts := by
                      intro js
                      induction js with
                      | nil =>
                          intro opts _ h
                          simpa [pure, Except.pure] using h
                      | cons j rest ih =>
                          intro opts hlt h
                          obtain ⟨opt, restOpts, hj, hrest, rfl⟩ := mapM_cons_ok.mp h
                          have hjLt : j < e.lanes := hlt j List.mem_cons_self
                          have hrowChk : (Activation.compile e.orig).checkRow rom
                              (unpackLaneRow e.orig.name (Activation.compile e.orig).numVars row j) =
                              .ok ((Activation.compile e.orig).receive _,
                                   (Activation.compile e.orig).premises _) :=
                            Chip.checkRow_iff.mpr ⟨hlaneValid j hjLt, rfl⟩
                          have hbaseWeigh : vplan.base.weigh rom
                              ⟨unpackLaneRow e.orig.name (Activation.compile e.orig).numVars row j,
                               mults.getD j 0⟩ = .ok opt := by
                            unfold Grouping.Plan.weigh Grouping.Plan.inspectRow
                            dsimp only
                            have hchipName : (unpackLaneRow e.orig.name (Activation.compile e.orig).numVars row j).chip = e.orig.name := rfl
                            simp only [hchipName, hsing, hrowChk]
                            unfold weighVecLane at hj
                            dsimp only at hj
                            by_cases hact : (unpackLaneRow e.orig.name (Activation.compile e.orig).numVars row j).assignment e.orig.numVars = 1
                            · simp only [hact, ↓reduceIte, Except.ok.injEq] at hj ⊢
                              exact hj
                            · simp only [hact, ↓reduceIte] at hj ⊢
                              by_cases hm0 : mults.getD j 0 = 0
                              · simp only [hm0, ↓reduceIte, Except.ok.injEq] at hj ⊢
                                exact hj
                              · simp only [hm0, ↓reduceIte] at hj; cases hj
                          rw [List.map_cons]
                          exact mapM_cons_ok.mpr ⟨opt, restOpts, hbaseWeigh,
                            ih restOpts (fun k hk => hlt k (List.mem_cons_of_mem j hk)) hrest, rfl⟩
                    exact hmap (List.range e.lanes) laneOpts (fun j hj => List.mem_range.mp hj) hlanes

/-- **Vectorized Plan Soundness (`VectorizedPlan.checkMemo_sound`):**
any trace accepted by a certified `VectorizedPlan`'s memo checker lifts to an accepted trace
of the underlying `Grouping.Plan.checkMemo` with identical active LogUp rules. -/
theorem VectorizedPlan.checkMemo_sound (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) {rom : WireROM F} {root : Message F}
    {rows : List (VecPlanRow F)}
    (hcheck : vplan.checkMemo rom root rows = .ok ()) :
    vplan.base.checkMemo rom root (vplan.liftWeightedRows rows) = .ok () := by
  unfold VectorizedPlan.checkMemo at hcheck
  cases hctx : source.checkContext rom root with
  | error err => rw [hctx] at hcheck; cases hcheck
  | ok u =>
      cases u
      simp only [hctx] at hcheck
      cases hmap : rows.mapM (vplan.weighRow rom) with
      | error err => rw [hmap] at hcheck; cases hcheck
      | ok rowRules =>
          simp only [hmap] at hcheck
          have hbal : (Balance.accumulator (fun c => decide (source.MapClaim c)) root
              rowRules.flatten).isZero = true := by
            by_cases hz : (Balance.accumulator (fun c => decide (source.MapClaim c)) root
                rowRules.flatten).isZero = true
            · exact hz
            · simp only [hz, ↓reduceIte] at hcheck; cases hcheck
          have hlift : ∀ (rs : List (VecPlanRow F)) (rrs : List (List (RuleClaims (Message F) × Int))),
              rs.mapM (vplan.weighRow rom) = .ok rrs →
              ∃ opts, (vplan.liftWeightedRows rs).mapM (vplan.base.weigh rom) = .ok opts ∧
                Grouping.activeRules opts = rrs.flatten := by
            intro rs
            induction rs with
            | nil =>
                intro rrs h
                simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
                subst h
                exact ⟨[], rfl, rfl⟩
            | cons r rest ih =>
                intro rrs h
                obtain ⟨rRules, restRules, hr, hrest, rfl⟩ := mapM_cons_ok.mp h
                obtain ⟨o1, ho1, ha1⟩ := weighRow_liftRow_eq vplan hvalid rom r hr
                obtain ⟨o2, ho2, ha2⟩ := ih restRules hrest
                refine ⟨o1 ++ o2, ?_, ?_⟩
                · simp only [VectorizedPlan.liftWeightedRows, List.flatMap_cons]
                  exact mapM_append_ok (vplan.base.weigh rom) ho1 ho2
                · rw [activeRules_append, ha1, ha2, List.flatten_cons]
          obtain ⟨opts, hopts, hact⟩ := hlift rows rowRules hmap
          unfold Grouping.Plan.checkMemo
          simp only [hctx, hopts, hact, hbal, ↓reduceIte]

/-- **Headline End-to-End Depth + Grouped + Activated + Vectorized Goldilocks Soundness:**
any trace accepted by a certified `VectorizedPlan` built over a depth-certified `Grouping.Plan`
with weighted row count `vplan.weightedRowCount rows ≤ 2^39` yields independent Goldilocks
source evaluation `prepared.EvalFn external args value heap` with faithful ROM representation. -/
theorem depth_vectorized_grouped_activated_heap_sound_goldilocks
    {program : Modules.Program Library.U32.Goldilocks.F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Library.U32.Goldilocks.F)}
    {result : Value Library.U32.Goldilocks.F}
    {wires : List (WireValue Library.U32.Goldilocks.F)}
    {output : WireValue Library.U32.Goldilocks.F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Library.U32.Goldilocks.F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (VecPlanRow Library.U32.Goldilocks.F)}
    (bound : vplan.weightedRowCount rows ≤ 2 ^ 39)
    (checked : vplan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result :=
  prepared.depth_grouped_activated_heap_sound_goldilocks compiled physical certified bits
    vplan.base activated selected valid signed rooted outside
    ((vplan.liftWeightedRows_length_le rows).trans bound)
    (vplan.checkMemo_sound hvalid checked)
    arguments decoded

/-- Per-lane multiplicity extracted from a batch of weighted rows (`0` for silent tail lanes). -/
private def batchLaneMult (batch : List (WeightedRow F)) (j : Nat) : Int :=
  match batch[j]? with
  | some w => w.multiplicity
  | none => 0

/-- Pack one batch of weighted rows into a vectorized physical row with `K` lane multiplicities. -/
private def packVecBatchRow (e : VectorizedSingle F) (batch : List (WeightedRow F)) : VecPlanRow F :=
  VecPlanRow.vectorized
    (packWeightedBatchRow (Activation.compile e.orig) e.lanes e.orig.name batch)
    ((List.range e.lanes).map (batchLaneMult batch))

/-- Pack a `Grouping.Plan` weighted trace into a `VectorizedPlan` trace: unvectorized single and
grouped rows remain `.scalar`, while each vectorized chip `e` packs its rows into `⌈N_e / e.lanes⌉`
horizontal `.vectorized` rows with all-zero silent tail lanes. -/
def VectorizedPlan.packWeightedRowsFromBase (vplan : VectorizedPlan source id)
    (wrows : List (WeightedRow F)) : List (VecPlanRow F) :=
  let vecNames := vplan.entries.map (·.orig.name)
  let unvec := (wrows.filter fun w => !vecNames.contains w.row.chip).map VecPlanRow.scalar
  let vec := vplan.entries.flatMap fun e =>
    (chunkList e.lanes (wrows.filter fun w => w.row.chip == e.orig.name)).map (packVecBatchRow e)
  unvec ++ vec

/-- Count rows belonging to chip `name` in a base `Grouping.Plan` weighted trace. -/
def baseChipRowCount (name : String) (wrows : List (WeightedRow F)) : Nat :=
  (wrows.filter fun w => w.row.chip == name).length

/-- Count vectorized physical rows belonging to chip `name` in a `VectorizedPlan` trace. -/
def vecPlanPhysicalRowCount (name : String) (rows : List (VecPlanRow F)) : Nat :=
  (rows.filter fun
    | .vectorized r _ => r.chip == name
    | .scalar _ => false).length

private theorem filter_vecPlan_scalar_map (name : String) (ws : List (WeightedRow F)) :
    (ws.map VecPlanRow.scalar).filter (fun
      | .vectorized r _ => r.chip == name
      | .scalar _ => false) = [] := by
  induction ws with
  | nil => rfl
  | cons _ rest ih => simp [ih]

private theorem find?_of_mem_nodup_name {α : Type} (key : α → String) :
    ∀ {xs : List α} {x : α}, (xs.map key).Nodup → x ∈ xs →
      xs.find? (fun y => key y == key x) = some x
  | [], _, _, h => by cases h
  | y :: rest, x, hnd, hmem => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp
      · have hne : key y ≠ key x := fun heq =>
          hnd.1 (List.mem_map.mpr ⟨x, htail, heq.symm⟩)
        simp [beq_false_of_ne hne, find?_of_mem_nodup_name key hnd.2 htail]

private theorem mapM_perm_ok {ε α β : Type} (f : α → Except ε β) :
    ∀ {xs ys : List α} {ox : List β}, xs.Perm ys → xs.mapM f = .ok ox →
      ∃ oy, ys.mapM f = .ok oy ∧ ox.Perm oy
  | _, _, ox, .nil, h => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨[], rfl, List.Perm.nil⟩
  | _, _, ox, .cons _ hp, h => by
      obtain ⟨b, bs, hfx, hrest, rfl⟩ := mapM_cons_ok.mp h
      obtain ⟨oy, hoy, hperm⟩ := mapM_perm_ok f hp hrest
      exact ⟨b :: oy, mapM_cons_ok.mpr ⟨b, oy, hfx, hoy, rfl⟩, List.Perm.cons b hperm⟩
  | _, _, ox, .swap _ _ _, h => by
      obtain ⟨by_, r1, hfy, hr1, rfl⟩ := mapM_cons_ok.mp h
      obtain ⟨bx, bl, hfx, hl, rfl⟩ := mapM_cons_ok.mp hr1
      exact ⟨bx :: by_ :: bl,
        mapM_cons_ok.mpr ⟨bx, by_ :: bl, hfx, mapM_cons_ok.mpr ⟨by_, bl, hfy, hl, rfl⟩, rfl⟩,
        List.Perm.swap bx by_ bl⟩
  | _, _, ox, .trans hp1 hp2, h => by
      obtain ⟨om, hm, hpm1⟩ := mapM_perm_ok f hp1 h
      obtain ⟨oy, hy, hpm2⟩ := mapM_perm_ok f hp2 hm
      exact ⟨oy, hy, hpm1.trans hpm2⟩

private theorem activeRules_perm {α : Type} {xs ys : List (Option α)} (hp : xs.Perm ys) :
    (Grouping.activeRules xs).Perm (Grouping.activeRules ys) := by
  unfold Grouping.activeRules
  exact hp.filterMap _

private theorem mapM_split_ok {ε α β : Type} (f : α → Except ε β)
    {xs ys : List α} {out : List β} (h : (xs ++ ys).mapM f = .ok out) :
    ∃ ox oy, xs.mapM f = .ok ox ∧ ys.mapM f = .ok oy ∧ out = ox ++ oy := by
  induction xs generalizing out with
  | nil => exact ⟨[], out, rfl, h, rfl⟩
  | cons x rest ih =>
      rw [List.cons_append] at h
      obtain ⟨b, bs, hfx, hrest, rfl⟩ := mapM_cons_ok.mp h
      obtain ⟨ox, oy, hox, hoy, rfl⟩ := ih hrest
      exact ⟨b :: ox, oy, mapM_cons_ok.mpr ⟨b, ox, hfx, hox, rfl⟩, hoy, rfl⟩

/-- **Vectorized Plan Prover Completeness & Exact `⌈N_e / K⌉` Row Bound
(`VectorizedPlan.packWeightedRows_complete`):**
any accepted `Grouping.Plan.checkMemo` trace packs into an accepted `VectorizedPlan.checkMemo`
trace in which every vectorized chip `e ∈ vplan.entries` occupies **exact `⌈N_e / e.lanes⌉`**
physical rows. -/
theorem VectorizedPlan.packWeightedRows_complete (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) {rom : WireROM F} {root : Message F}
    {wrows : List (WeightedRow F)}
    (hcheck : vplan.base.checkMemo rom root wrows = .ok ()) :
    vplan.checkMemo rom root (vplan.packWeightedRowsFromBase wrows) = .ok () ∧
      ∀ e ∈ vplan.entries,
        vecPlanPhysicalRowCount e.orig.name (vplan.packWeightedRowsFromBase wrows) =
          (baseChipRowCount e.orig.name wrows + e.lanes - 1) / e.lanes := by
  have hv := hvalid
  simp only [VectorizedPlan.checkValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hv
  have hnd : (vplan.entries.map (·.orig.name)).Nodup := hv.1
  obtain ⟨baseOpts, hbaseMap, hbaseZero⟩ := Grouping.Plan.checkMemo_weighed hcheck
  have hctx : source.checkContext rom root = .ok () := by
    unfold Grouping.Plan.checkMemo at hcheck
    cases hc : source.checkContext rom root with
    | error err => simp [hc] at hcheck
    | ok u => cases u; rfl
  -- Partition `wrows` by `vplan.entries` chip names
  set vecNames := vplan.entries.map (·.orig.name)
  set unvecW := wrows.filter fun w => !vecNames.contains w.row.chip
  set vecPartW := vplan.entries.flatMap fun e => wrows.filter fun w => w.row.chip == e.orig.name
  have hpartEq : vecPartW = vecNames.flatMap fun nm => wrows.filter fun w => w.row.chip == nm := by
    simp [vecPartW, vecNames, List.flatMap_map]
  have hpermPart : (unvecW ++ vecPartW).Perm wrows := by
    rw [hpartEq]
    exact perm_filter_partition (fun w : WeightedRow F => w.row.chip) vecNames hnd wrows
  obtain ⟨partOpts, hpartMap, hpermOpts⟩ := mapM_perm_ok (vplan.base.weigh rom) hpermPart.symm hbaseMap
  obtain ⟨unvecOpts, vecPartOpts, hunvecMap, hvecPartMap, hpartSplit⟩ := mapM_split_ok (vplan.base.weigh rom) hpartMap
  -- Pack unvectorized scalar rows
  have hunvecWeighGen : ∀ (ws : List (WeightedRow F))
      (os : List (Option (RuleClaims (Message F) × Int))),
      ws.mapM (vplan.base.weigh rom) = .ok os →
      (ws.map VecPlanRow.scalar).mapM (vplan.weighRow rom) = .ok (os.map optToList) ∧
      (os.map optToList).flatten = Grouping.activeRules os := by
    intro ws
    induction ws with
    | nil =>
        intro os hm
        simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        exact ⟨rfl, rfl⟩
    | cons w rest ih =>
        intro os hm
        obtain ⟨opt, restOpts, hw, hrest, rfl⟩ := mapM_cons_ok.mp hm
        obtain ⟨ihM, ihF⟩ := ih restOpts hrest
        constructor
        · have h1 : vplan.weighRow rom (.scalar w) = .ok (optToList opt) := by
            cases opt <;> simp only [VectorizedPlan.weighRow, hw, optToList]
          rw [List.map_cons, List.map_cons]
          exact mapM_cons_ok.mpr ⟨optToList opt, restOpts.map optToList, h1, ihM, rfl⟩
        · cases opt <;> simp [optToList, ihF]
  have hunvecWeigh := hunvecWeighGen unvecW unvecOpts hunvecMap
  -- Pack one batch of a vectorized chip `e`
  have hbatchWeigh : ∀ (e : VectorizedSingle F), e ∈ vplan.entries →
      ∀ (batch : List (WeightedRow F)) (bOpts : List (Option (RuleClaims (Message F) × Int))),
        batch.length ≤ e.lanes →
        (∀ w ∈ batch, w.row.chip = e.orig.name) →
        batch.mapM (vplan.base.weigh rom) = .ok bOpts →
        vplan.weighRow rom (packVecBatchRow e batch) = .ok (Grouping.activeRules bOpts) := by
    intro e he batch bOpts hbLe hchips hbMap
    unfold packVecBatchRow
    obtain ⟨⟨⟨⟨⟨_, hsing⟩, hvecName⟩, hvecChk⟩, hsilent⟩, _⟩ := hv.2 e he
    have hfindE : vplan.entries.find? (·.orig.name == e.orig.name) = some e :=
      find?_of_mem_nodup_name (fun x : VectorizedSingle F => x.orig.name) hnd he
    set act := Activation.compile e.orig
    set packed := packWeightedBatchRow act e.lanes e.orig.name batch
    set mults := (List.range e.lanes).map (batchLaneMult batch)
    have hmemBase : ∀ (j : Nat) (hj : j < batch.length),
        ∃ opt, bOpts[j]? = some opt ∧ vplan.base.weigh rom batch[j] = .ok opt ∧
          act.ValidRow rom batch[j].row := by
      have hall : ∀ (ws : List (WeightedRow F)) (os : List (Option (RuleClaims (Message F) × Int))),
          (∀ w ∈ ws, w.row.chip = e.orig.name) →
          ws.mapM (vplan.base.weigh rom) = .ok os →
          ∀ (j : Nat) (hj : j < ws.length),
            ∃ opt, os[j]? = some opt ∧ vplan.base.weigh rom ws[j] = .ok opt ∧
              act.ValidRow rom ws[j].row := by
        intro ws
        induction ws with
        | nil => intro _ _ _ j hj; cases hj
        | cons w rest ih =>
            intro os hcs hm j hj
            obtain ⟨opt, restOs, hw, hrest, rfl⟩ := mapM_cons_ok.mp hm
            cases j with
            | zero =>
                refine ⟨opt, rfl, hw, ?_⟩
                have hwName : w.row.chip = e.orig.name := hcs w List.mem_cons_self
                unfold Grouping.Plan.weigh Grouping.Plan.inspectRow at hw
                simp only [hwName, hsing] at hw
                cases hcr : (Activation.compile e.orig).checkRow rom w.row with
                | error err => simp only [hcr] at hw; cases hw
                | ok cl => exact (Chip.checkRow_iff.mp hcr).1
            | succ j' =>
                exact ih restOs (fun u hu => hcs u (List.mem_cons_of_mem w hu)) hrest j'
                  (Nat.lt_of_succ_lt_succ hj)
      exact hall batch bOpts hchips hbMap
    have hbOptsLen : bOpts.length = batch.length := mapM_length_of_ok hbMap
    have hbatchValid : ∀ w ∈ batch, act.ValidRow rom w.row := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      obtain ⟨_, _, _, hval⟩ := hmemBase j hj
      exact hval
    have hcomp := vectorize_chip_weighted_complete hvecChk rom hbLe (Or.inr hsilent) hbatchValid
    have hpackedValid : e.vec.ValidRow rom packed := by
      simpa [packed, hvecName] using hcomp.2.2.1
    have hpackedChk : e.vec.checkRow rom packed =
        .ok (e.vec.receive packed, e.vec.premises packed) := Chip.checkRow_iff.mpr ⟨hpackedValid, rfl⟩
    have hhlens : ∀ r ∈ batch.map WeightedRow.row, r.values.length = act.numVars := by
      intro r hr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
      exact (hbatchValid w hw).2.1
    have hlaneMap :
        (List.range e.lanes).mapM (fun j => weighVecLane e packed (mults.getD j 0) j) =
          .ok (bOpts ++ List.replicate (e.lanes - batch.length) none) := by
      have haux : ∀ m (hm : m ≤ e.lanes),
          (List.range m).mapM (fun j => weighVecLane e packed (mults.getD j 0) j) =
            .ok (bOpts.take m ++ List.replicate (m - batch.length) none) := by
        intro m hm
        induction m with
        | zero => simp [pure, Except.pure]
        | succ m ih =>
            rw [List.range_succ]
            have hmLt : m < e.lanes := by omega
            have hmultM : mults.getD m 0 = batchLaneMult batch m := by
              simp [mults, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmLt]
            have hunpackM : unpackLaneRow e.orig.name act.numVars packed m =
                match batch[m]? with
                | some w => ⟨e.orig.name, w.row.values⟩
                | none => ⟨e.orig.name, List.replicate act.numVars 0⟩ := by
              have hu := unpackLaneRow_packBatchRow (orig := act) e.lanes e.orig.name hhlens hmLt
              have hnameAct : act.name = e.orig.name := rfl
              rw [hnameAct] at hu
              change unpackLaneRow e.orig.name act.numVars
                (packBatchRow act e.lanes e.orig.name (batch.map WeightedRow.row)) m = _
              rw [hu, List.getElem?_map]
              cases batch[m]? with
              | none => simp [padLaneValues, hsilent]
              | some _ => rfl
            by_cases hmb : m < batch.length
            · obtain ⟨opt, hoptGet, hwOk, hvalM⟩ := hmemBase m hmb
              have hmultVal : batchLaneMult batch m = batch[m].multiplicity := by
                simp [batchLaneMult, List.getElem?_eq_getElem hmb]
              have hlaneStep : weighVecLane e packed (mults.getD m 0) m = .ok opt := by
                have hc := hchips batch[m] (List.getElem_mem hmb)
                have hrowEq : (⟨e.orig.name, batch[m].row.values⟩ : Row F) = batch[m].row := by
                  cases hr : batch[m].row with
                  | mk chipName vals =>
                      simp only [hr] at hc
                      simp [hc]
                have hunpackVal : unpackLaneRow e.orig.name act.numVars packed m = batch[m].row := by
                  rw [hunpackM, List.getElem?_eq_getElem hmb]
                  exact hrowEq
                rw [hmultM, hmultVal]
                unfold weighVecLane
                dsimp only
                change (if (unpackLaneRow e.orig.name act.numVars packed m).assignment e.orig.numVars = 1 then
                  Except.ok (some ((act.receive (unpackLaneRow e.orig.name act.numVars packed m),
                              act.premises (unpackLaneRow e.orig.name act.numVars packed m)), batch[m].multiplicity))
                  else if batch[m].multiplicity = 0 then Except.ok none
                  else Except.error s!"vectorized chip {e.orig.name}: inactive padding lane {m} provides a claim") = Except.ok opt
                simp only [hunpackVal]
                unfold Grouping.Plan.weigh Grouping.Plan.inspectRow at hwOk
                have hcr : (Activation.compile e.orig).checkRow rom batch[m].row =
                    .ok ((Activation.compile e.orig).receive batch[m].row,
                         (Activation.compile e.orig).premises batch[m].row) :=
                  Chip.checkRow_iff.mpr ⟨hvalM, rfl⟩
                simp only [hc, hsing, hcr] at hwOk
                by_cases hactM : batch[m].row.assignment e.orig.numVars = 1
                · simp only [hactM, ↓reduceIte, Except.ok.injEq] at hwOk ⊢
                  exact hwOk
                · simp only [hactM, ↓reduceIte] at hwOk ⊢
                  by_cases hm0 : batch[m].multiplicity = 0
                  · simp only [hm0, ↓reduceIte, Except.ok.injEq] at hwOk ⊢
                    exact hwOk
                  · simp only [hm0, ↓reduceIte] at hwOk; cases hwOk
              have hsingle : [m].mapM (fun j => weighVecLane e packed (mults.getD j 0) j) = .ok [opt] :=
                mapM_singleton_ok hlaneStep
              have happ := mapM_append_ok (fun j => weighVecLane e packed (mults.getD j 0) j)
                (ih (by omega)) hsingle
              have hsub0 : m - batch.length = 0 := by omega
              have hsub1 : m + 1 - batch.length = 0 := by omega
              have hmbOpt : m < bOpts.length := by rw [hbOptsLen]; exact hmb
              have hoptElem : bOpts[m]'hmbOpt = opt := by
                rw [List.getElem?_eq_getElem hmbOpt] at hoptGet
                exact Option.some.inj hoptGet
              rw [hsub0, List.replicate_zero, List.append_nil] at happ
              rw [hsub1, List.replicate_zero, List.append_nil,
                List.take_succ_eq_append_getElem hmbOpt, hoptElem]
              exact happ
            · have hge : batch.length ≤ m := Nat.le_of_not_lt hmb
              have hmultVal : batchLaneMult batch m = 0 := by
                simp [batchLaneMult, List.getElem?_eq_none hge]
              have hlaneStep : weighVecLane e packed (mults.getD m 0) m = .ok none := by
                have hunpackVal : unpackLaneRow e.orig.name act.numVars packed m =
                    ⟨e.orig.name, List.replicate act.numVars 0⟩ := by
                  rw [hunpackM, List.getElem?_eq_none hge]
                have hzeroAssign : (⟨e.orig.name, List.replicate act.numVars 0⟩ : Row F).assignment e.orig.numVars = 0 := by
                  simp only [Row.assignment, Scalar.Circuit.Row.assignment]
                  have hlt : e.orig.numVars < act.numVars := by simp [act, Activation.compile]
                  simp [hlt]
                rw [hmultM, hmultVal]
                unfold weighVecLane
                dsimp only
                change (if (unpackLaneRow e.orig.name act.numVars packed m).assignment e.orig.numVars = 1 then
                  Except.ok (some ((act.receive (unpackLaneRow e.orig.name act.numVars packed m),
                              act.premises (unpackLaneRow e.orig.name act.numVars packed m)), (0 : Int)))
                  else if (0 : Int) = 0 then Except.ok none
                  else Except.error s!"vectorized chip {e.orig.name}: inactive padding lane {m} provides a claim") = Except.ok none
                simp only [hunpackVal, hzeroAssign, zero_ne_one, ↓reduceIte]
              have hsingle : [m].mapM (fun j => weighVecLane e packed (mults.getD j 0) j) = .ok [none] :=
                mapM_singleton_ok hlaneStep
              have happ := mapM_append_ok (fun j => weighVecLane e packed (mults.getD j 0) j)
                (ih (by omega)) hsingle
              have hgeOpt : bOpts.length ≤ m := by rw [hbOptsLen]; exact hge
              have htake1 : bOpts.take m = bOpts := List.take_of_length_le hgeOpt
              have htake2 : bOpts.take (m + 1) = bOpts := List.take_of_length_le (by omega)
              have hrep : List.replicate (m - batch.length) (none : Option (RuleClaims (Message F) × Int)) ++ [none] =
                  List.replicate (m + 1 - batch.length) none := by
                rw [show m + 1 - batch.length = (m - batch.length) + 1 by omega,
                  List.replicate_succ']
              rw [htake1, List.append_assoc, hrep] at happ
              rw [htake2]
              exact happ
      have hKaux := haux e.lanes le_rfl
      rw [List.take_of_length_le (by rw [hbOptsLen]; exact hbLe)] at hKaux
      exact hKaux
    have hactRep : Grouping.activeRules (bOpts ++ List.replicate (e.lanes - batch.length) none) =
        Grouping.activeRules bOpts := by
      rw [activeRules_append]
      have hnone : ∀ n, Grouping.activeRules (List.replicate n (none : Option (RuleClaims (Message F) × Int))) = [] := by
        intro n; induction n with
        | zero => rfl
        | succ _ ih => simp [List.replicate_succ, ih]
      rw [hnone, List.append_nil]
    unfold VectorizedPlan.weighRow
    have hchipP : packed.chip = e.orig.name := rfl
    have hmultNe : (mults.length != e.lanes) = false := by simp [mults]
    simp only [hchipP, hfindE, hmultNe, Bool.false_eq_true, ↓reduceIte,
      hpackedChk, hlaneMap, hactRep]
  -- Pack all batches across `vplan.entries`
  have hvecPartWeigh : ∀ (es : List (VectorizedSingle F))
      (opts : List (Option (RuleClaims (Message F) × Int))),
      (∀ e ∈ es, e ∈ vplan.entries) →
      (es.flatMap fun e => wrows.filter fun w => w.row.chip == e.orig.name).mapM (vplan.base.weigh rom) = .ok opts →
      ∃ outRules,
        (es.flatMap fun e =>
          (chunkList e.lanes (wrows.filter fun w => w.row.chip == e.orig.name)).map (packVecBatchRow e)).mapM
          (vplan.weighRow rom) = .ok outRules ∧
        outRules.flatten = Grouping.activeRules opts := by
    intro es
    induction es with
    | nil =>
        intro opts _ hm
        simp only [List.flatMap_nil, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        exact ⟨[], rfl, rfl⟩
    | cons e rest ih =>
        intro opts hes hm
        rw [List.flatMap_cons] at hm
        obtain ⟨eOpts, restOpts, heMap, hrestMap, rfl⟩ := mapM_split_ok (vplan.base.weigh rom) hm
        have heIn : e ∈ vplan.entries := hes e List.mem_cons_self
        have heLanesPos : 1 ≤ e.lanes := by
          obtain ⟨⟨⟨⟨⟨⟨hge2, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hv.2 e heIn
          omega
        have hchunksWeigh : ∀ (bs : List (List (WeightedRow F)))
            (os : List (Option (RuleClaims (Message F) × Int))),
            (∀ b ∈ bs, b.length ≤ e.lanes ∧ ∀ w ∈ b, w.row.chip = e.orig.name) →
            bs.flatten.mapM (vplan.base.weigh rom) = .ok os →
            ∃ bRules,
              (bs.map (packVecBatchRow e)).mapM (vplan.weighRow rom) = .ok bRules ∧
              bRules.flatten = Grouping.activeRules os := by
          intro bs
          induction bs with
          | nil =>
              intro os _ hbm
              simp only [List.flatten_nil, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hbm
              subst hbm
              exact ⟨[], rfl, rfl⟩
          | cons b brest ihb =>
              intro os hbs hbm
              rw [List.flatten_cons] at hbm
              obtain ⟨bo, bro, hbo, hbro, rfl⟩ := mapM_split_ok (vplan.base.weigh rom) hbm
              have hbProp := hbs b List.mem_cons_self
              have hb1 := hbatchWeigh e heIn b bo hbProp.1 hbProp.2 hbo
              obtain ⟨brRules, hbrMap, hbrFlat⟩ := ihb bro
                (fun b' hb' => hbs b' (List.mem_cons_of_mem b hb')) hbro
              refine ⟨Grouping.activeRules bo :: brRules, ?_, ?_⟩
              · rw [List.map_cons]
                exact mapM_cons_ok.mpr ⟨Grouping.activeRules bo, brRules, hb1, hbrMap, rfl⟩
              · rw [List.flatten_cons, hbrFlat, activeRules_append]
        have hflatEq : (chunkList e.lanes (wrows.filter fun w => w.row.chip == e.orig.name)).flatten =
            wrows.filter fun w => w.row.chip == e.orig.name :=
          chunkList_flatten heLanesPos _
        have hchunkProps : ∀ b ∈ chunkList e.lanes (wrows.filter fun w => w.row.chip == e.orig.name),
            b.length ≤ e.lanes ∧ ∀ w ∈ b, w.row.chip = e.orig.name := by
          intro b hb
          refine ⟨(chunkList_mem_bounds heLanesPos hb).2, fun w hw => ?_⟩
          have hwIn : w ∈ wrows.filter fun w => w.row.chip == e.orig.name := by
            rw [← hflatEq]
            exact List.mem_flatten.mpr ⟨b, hb, hw⟩
          exact beq_iff_eq.mp (List.mem_filter.mp hwIn).2
        rw [← hflatEq] at heMap
        obtain ⟨eRules, heRulesMap, heRulesFlat⟩ := hchunksWeigh _ eOpts hchunkProps heMap
        obtain ⟨rRules, hrRulesMap, hrRulesFlat⟩ := ih restOpts
          (fun x hx => hes x (List.mem_cons_of_mem e hx)) hrestMap
        refine ⟨eRules ++ rRules, ?_, ?_⟩
        · rw [List.flatMap_cons]
          exact mapM_append_ok (vplan.weighRow rom) heRulesMap hrRulesMap
        · rw [List.flatten_append, heRulesFlat, hrRulesFlat, activeRules_append]
  obtain ⟨vecOutRules, hvecOutMap, hvecOutFlat⟩ :=
    hvecPartWeigh vplan.entries vecPartOpts (fun _ h => h) hvecPartMap
  have hpackEq : vplan.packWeightedRowsFromBase wrows =
      unvecW.map VecPlanRow.scalar ++
      vplan.entries.flatMap fun e =>
        (chunkList e.lanes (wrows.filter fun w => w.row.chip == e.orig.name)).map (packVecBatchRow e) := rfl
  -- Combine unvec + vec and prove exact row count
  constructor
  · have hcombMap := mapM_append_ok (vplan.weighRow rom) hunvecWeigh.1 hvecOutMap
    unfold VectorizedPlan.checkMemo
    rw [hpackEq]
    simp only [hctx, hcombMap]
    have hflatPerm :
        (unvecOpts.map optToList ++ vecOutRules).flatten.Perm
          (Grouping.activeRules baseOpts) := by
      rw [List.flatten_append, hunvecWeigh.2, hvecOutFlat, ← activeRules_append, ← hpartSplit]
      exact activeRules_perm hpermOpts.symm
    have hzeroPack : (Balance.accumulator (fun c => decide (source.MapClaim c)) root
        (unvecOpts.map optToList ++ vecOutRules).flatten).isZero = true := by
      rw [balance_accumulator_isZero_of_perm _ _ hflatPerm]
      exact hbaseZero
    simp only [hzeroPack, ↓reduceIte]
  · intro e he
    have heLanesPos : 1 ≤ e.lanes := by
      obtain ⟨⟨⟨⟨⟨⟨hge2, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hv.2 e he
      omega
    unfold vecPlanPhysicalRowCount
    rw [hpackEq, List.filter_append, filter_vecPlan_scalar_map, List.nil_append]
    have hauxCount : ∀ (es : List (VectorizedSingle F)),
        (es.map (·.orig.name)).Nodup → e ∈ es →
        ((es.flatMap fun x =>
          (chunkList x.lanes (wrows.filter fun w => w.row.chip == x.orig.name)).map (packVecBatchRow x)).filter fun
            | .vectorized r _ => r.chip == e.orig.name
            | .scalar _ => false).length =
          (chunkList e.lanes (wrows.filter fun w => w.row.chip == e.orig.name)).length := by
      intro es
      induction es with
      | nil => intro _ h; cases h
      | cons x rest ih =>
          intro hndX hmem
          simp only [List.map_cons, List.nodup_cons] at hndX
          simp only [List.flatMap_cons, List.filter_append, List.length_append]
          have hsingle : ∀ (y : VectorizedSingle F) (bs : List (List (WeightedRow F))),
              ((bs.map (packVecBatchRow y)).filter fun
                | .vectorized r _ => r.chip == e.orig.name
                | .scalar _ => false).length =
              if y.orig.name = e.orig.name then bs.length else 0 := by
            intro y bs
            induction bs with
            | nil => simp
            | cons b bs ihb =>
                rw [List.map_cons, List.filter_cons]
                dsimp only [packVecBatchRow]
                by_cases hy : y.orig.name = e.orig.name
                · have hchip : ((packWeightedBatchRow (Activation.compile y.orig) y.lanes y.orig.name b).chip == e.orig.name) = true := by
                    simp [packWeightedBatchRow, packBatchRow, hy]
                  simp only [hchip, ↓reduceIte, List.length_cons]
                  rw [ihb]; simp [hy]
                · have hchip : ((packWeightedBatchRow (Activation.compile y.orig) y.lanes y.orig.name b).chip == e.orig.name) = false := by
                    simp [packWeightedBatchRow, packBatchRow, beq_false_of_ne hy]
                  simp only [hchip, Bool.false_eq_true, ↓reduceIte]
                  rw [ihb]; simp [hy]
          rcases List.mem_cons.mp hmem with rfl | htail
          · rw [hsingle e _]
            simp only [↓reduceIte]
            have hrest0 : ((rest.flatMap fun y =>
                (chunkList y.lanes (wrows.filter fun w => w.row.chip == y.orig.name)).map (packVecBatchRow y)).filter fun
                  | .vectorized r _ => r.chip == e.orig.name
                  | .scalar _ => false).length = 0 := by
              apply List.length_eq_zero_iff.mpr
              apply List.filter_eq_nil_iff.mpr
              intro trow ht
              obtain ⟨y, hyMem, hyMap⟩ := List.mem_flatMap.mp ht
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp hyMap
              have hne : y.orig.name ≠ e.orig.name := fun heq =>
                hndX.1 (List.mem_map.mpr ⟨y, hyMem, heq⟩)
              simp [packVecBatchRow, packWeightedBatchRow, packBatchRow, beq_false_of_ne hne]
            rw [hrest0, Nat.add_zero]
          · have hne : x.orig.name ≠ e.orig.name := fun heq =>
              hndX.1 (List.mem_map.mpr ⟨e, htail, heq.symm⟩)
            rw [hsingle x _]
            simp only [hne, ↓reduceIte, Nat.zero_add]
            exact ih hndX.2 htail
    rw [hauxCount vplan.entries hnd he, chunkList_length heLanesPos]
    rfl

/-- Lower all function circuits of a `VectorizedPlan` in chip-list order: unvectorized singles
via `MultiStarkSpec.lowerSingleChip`, vectorized singles via `lowerVectorizedChip`, and groups
via `MultiStarkSpec.lowerGroupLayout` at the first appearance of any member chip. -/
def lowerVectorizedPlanFunctionsOrdered (callableId : String → Nat)
    (vplan : VectorizedPlan source id) : List (MultiStarkSpec.CircuitInput F) :=
  let step (acc : List String × List (MultiStarkSpec.CircuitInput F)) (chip : Circuit.Chip F) :
      List String × List (MultiStarkSpec.CircuitInput F) :=
    let (emittedGroups, out) := acc
    match vplan.base.groups.find? fun p => p.checked.layout.members.any (·.name == chip.name) with
    | some p =>
        let gname := p.checked.layout.name
        if emittedGroups.contains gname then (emittedGroups, out)
        else (gname :: emittedGroups, out ++ [MultiStarkSpec.lowerGroupLayout p.checked.layout])
    | none =>
        let k := vplan.lanesOf chip.name
        (emittedGroups,
          out ++ [lowerVectorizedChip callableId (Activation.compile chip) chip.numVars k])
  (source.chips.foldl step ([], [])).2

/-- Lower a complete Multi-STARK system with vectorized singles, fixed tables, and ROMs,
compiling each circuit and running `MultiStarkSpec.retune`. -/
def lowerVectorizedFullSystem (callableId : String → Nat)
    (vplan : VectorizedPlan source id)
    (fixedMaps : List MultiStarkSpec.FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool)
    (extDegree : Nat := MultiStarkSpec.goldilocksExtDegree)
    (romLayout : MultiStarkSpec.RomLayout := .vectorized) :
    List (MultiStarkSpec.CompiledCircuit F) :=
  let blowup := 2 ^ logBlowup
  let inputs :=
    lowerVectorizedPlanFunctionsOrdered callableId vplan ++
    MultiStarkSpec.lowerFixedTables (F := F) fixedMaps logBlowup ++
    MultiStarkSpec.lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout
  inputs.map fun inp => MultiStarkSpec.retune (MultiStarkSpec.compileCircuit inp extDegree) blowup extDegree

/-- With no vectorized entries, `lowerVectorizedFullSystem` is identical to
`MultiStarkSpec.lowerFullSystem`. -/
theorem lowerVectorizedFullSystem_empty_eq (callableId : String → Nat)
    (plan : Grouping.Plan source id)
    (fixedMaps : List MultiStarkSpec.FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool)
    (extDegree : Nat := MultiStarkSpec.goldilocksExtDegree)
    (romLayout : MultiStarkSpec.RomLayout := .vectorized) :
    lowerVectorizedFullSystem callableId ({ base := plan, entries := [] } : VectorizedPlan source id)
      fixedMaps romWidths logBlowup segmented extDegree romLayout =
    MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths
      logBlowup segmented extDegree romLayout := by
  suffices hfn :
      lowerVectorizedPlanFunctionsOrdered callableId ({ base := plan, entries := [] } : VectorizedPlan source id) =
      MultiStarkSpec.lowerPlanFunctionsOrdered callableId plan by
    unfold lowerVectorizedFullSystem MultiStarkSpec.lowerFullSystem
    dsimp only
    rw [hfn]
  unfold lowerVectorizedPlanFunctionsOrdered MultiStarkSpec.lowerPlanFunctionsOrdered
  dsimp only
  apply congrArg Prod.snd
  refine congrFun (congrFun (congrArg List.foldl ?_) ([], [])) source.chips
  funext acc chip
  rcases acc with ⟨emittedGroups, out⟩
  dsimp only
  cases plan.groups.find? fun p => p.checked.layout.members.any (·.name == chip.name) with
  | some _ => rfl
  | none => simp [VectorizedPlan.lanesOf, lowerVectorizedChip_one]

end VectorizedPlanSection

/-! ## 3. Narrow Hot Chip Vectorization Eligibility Pass (`selectVectorizePlan`) -/

section EligibilityPass

variable {F : Type} [Field F] [DecidableEq F]

/-- GPU quotient evaluator scratch-slot liveness regime governing the shared-memory
occupancy cliff (`slot_count > 195` drops occupancy to 1 warp/SM):
* `pinned`: `zeros` roots and lookup arguments stay pinned live until the end of the DAG.
* `streamedZeros`: `zeros` roots accumulate on the fly; lookup arguments stay pinned.
* `streamed`: both `zeros` roots and lookup arguments stream on the fly. -/
inductive VectorizeSlotMode where
  | pinned
  | streamedZeros
  | streamed
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Power-of-two horizontal lane candidates up to `maxLanes` (capped at `16`,
descending so largest profitable valid `K` wins ties). -/
def candidateLanesForMax (maxLanes : Nat) : List Nat :=
  ([16, 8, 4, 2] : List Nat).filter fun k => decide (k ≤ maxLanes)

/-- Configuration for narrow hot chip horizontal vectorization selection. -/
structure VectorizeConfig where
  /-- Maximum unvectorized activated `main_width` (`src.numVars + 2`) eligible for vectorization. -/
  maxNarrowMainWidth : Nat := 30
  /-- Candidate horizontal lane counts to consider (largest profitable valid `K` wins ties). -/
  candidateLanes : List Nat := [4, 2]
  /-- GPU quotient evaluator scratch-slot regime. -/
  slotMode : VectorizeSlotMode := .pinned
  /-- Strict upper bound on estimated quotient scratch slots (default `194`, strictly `< 195`). -/
  maxSlotCount : Nat := 194
  /-- Conservative per-lookup pinned scratch slot estimate. -/
  slotsPerLookup : Nat := 4
  /-- Upper bound on post-vectorization stage-1 `main_width` (must also be `< 65536` for VK `u16`). -/
  maxTotalMainWidth : Nat := 256
  /-- Forbid lane counts whose `lookup_groups::retune` bumps quotient degree above `max qOrig 2`
  (allowing profitable `q = 1 → 2` retune upgrades on degree-2 chips while forbidding any `q ≥ 4` bump). -/
  forbidQuotientIncrease : Bool := true
  /-- Minimum measured logical rows before vectorizing a chip when profile counts are provided. -/
  minLogicalRows : Nat := 1024
  /-- Default logical row count used to compare FFT cost when no profile count is supplied. -/
  defaultEvalRows : Nat := 65536
  /-- Multi-STARK commitment blowup exponent (`blowup = 2 ^ logBlowup`, default `4`). -/
  logBlowup : Nat := 2
  /-- Extension field degree (`3` for Goldilocks `ExtVal3`). -/
  extDegree : Nat := MultiStarkSpec.goldilocksExtDegree
  /-- Per-opened-base-column recursive aggregation (`AGGR-1`) cost in leaf FFT element-op
  equivalents per claim opening (`0` preserves pure leaf-FFT selection; calibrated Mathlib
  claim value is `~12_000_000` ops/col). When nonzero, `selectChipLanes` accepts `K ≥ 2` only
  when `vecFft + aggrColOps * vecOpenedCols < origFft + aggrColOps * origOpenedCols`. -/
  aggrColOps : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Diagnostic record for one single chip evaluated by `selectVectorizePlan`. -/
structure VectorizeDecision where
  name : String
  chosenLanes : Nat
  origMainWidth : Nat
  vecMainWidth : Nat
  origStage2 : Nat
  vecStage2 : Nat
  origQuotient : Nat
  vecQuotient : Nat
  estSlots : Nat
  origFft : Nat
  vecFft : Nat
  reason : String
  deriving Repr, BEq

/-- Conservative syntactic node count of an `AirExpr` (upper bound on interned DAG nodes). -/
def airExprNodes : MultiStarkSpec.AirExpr F → Nat
  | .const _ | .main _ | .mainNext _ | .preprocessed _
  | .isFirstRow | .isLastRow | .isTransition => 1
  | .neg a => 1 + airExprNodes a
  | .add a b | .sub a b | .mul a b => 1 + airExprNodes a + airExprNodes b

/-- Conservative total expression node count of a compiled circuit. -/
def compiledCircuitNodes (cc : MultiStarkSpec.CompiledCircuit F) : Nat :=
  let cNodes := (cc.constraints.map airExprNodes).sum
  let lNodes := (cc.lookups.map fun l =>
    airExprNodes l.multiplicity + (l.args.map airExprNodes).sum).sum
  cNodes + lNodes

/-- Live-DAG base scratch slot estimate from stage-1 column width and constraint node count. -/
def baseDagLiveSlots (main nodes : Nat) : Nat :=
  let est := (main * 75) / 100 + min 16 (nodes / 256)
  if nodes > 0 then min nodes est else est

/-- Estimated GPU quotient evaluator live scratch `slot_count` for a compiled circuit. -/
def estimateCircuitSlots (mode : VectorizeSlotMode)
    (main nodes zeros numLookups : Nat) (slotsPerLookup : Nat := 4) : Nat :=
  let base := baseDagLiveSlots main nodes
  let lookupSlots := slotsPerLookup * numLookups
  match mode with
  | .pinned => base + zeros + lookupSlots
  | .streamedZeros => base + lookupSlots
  | .streamed => base

/-- Bit length of a natural number (`0 ↦ 0`). -/
def bitLengthNat (n : Nat) : Nat :=
  if n == 0 then 0 else Nat.log2 n + 1

/-- Power-of-two padded trace height for `n` raw rows (`0 ↦ 0`). -/
def paddedHeight (n : Nat) : Nat :=
  if n == 0 then 0 else 2 ^ bitLengthNat (n - 1)

/-- `n * log2(n)` base-field FFT element operations (`0` for `n ≤ 1`). -/
def nlognNat (n : Nat) : Nat :=
  if n ≤ 1 then 0 else n * Nat.log2 n

/-- Exact Multi-STARK v6 base-field FFT element-ops for one circuit of height `height`:
`(W1 + W2 + D * Q) * (B + 1) * H log2 H + D * (Q * H) log2 (Q * H)`. -/
def circuitFftCost (main stage2 quotient height : Nat)
    (logBlowup : Nat := 2) (extDegree : Nat := MultiStarkSpec.goldilocksExtDegree) : Nat :=
  if height == 0 then 0
  else
    let blowup := 1 <<< logBlowup
    let lde := (blowup + 1) * nlognNat height
    (main + stage2 + extDegree * quotient) * lde +
      extDegree * nlognNat (quotient * height)

/-- Select the optimal safe horizontal lane count `K ∈ cfg.candidateLanes` (or `1` if none
qualifies) for one ungrouped single chip `src`, respecting the narrow width cap, `< 195`
GPU quotient slot ceiling, quotient-degree preservation, VK `u16` width cap, boolean lookup
enables, `checkVectorize`, and strict FFT reduction.
When `enablesAlreadyChecked = true`, skips the redundant `Tiling.Bridge.checkChipEnables src`
call (used when the caller has already verified `checkChipEnables` across all chips). -/
def selectChipLanes (cfg : VectorizeConfig) (callableId : String → Nat)
    (src : Circuit.Chip F) (isEntry : Bool) (rowCount? : Option Nat := none)
    (enablesAlreadyChecked : Bool := false) :
    VectorizeDecision :=
  let rawMainWidth := src.numVars + 2
  let mkFastReject (reason : String) : VectorizeDecision :=
    { name := src.name, chosenLanes := 1,
      origMainWidth := rawMainWidth, vecMainWidth := rawMainWidth,
      origStage2 := 0, vecStage2 := 0,
      origQuotient := 0, vecQuotient := 0,
      estSlots := 0, origFft := 0, vecFft := 0, reason }
  if isEntry then
    mkFastReject "entry chip"
  else if rawMainWidth > cfg.maxNarrowMainWidth then
    mkFastReject s!"main_width {rawMainWidth} > maxNarrowMainWidth {cfg.maxNarrowMainWidth}"
  else if match rowCount? with | some n => decide (n < cfg.minLogicalRows) | none => false then
    mkFastReject s!"row count below minLogicalRows {cfg.minLogicalRows}"
  else
    let act := Activation.compile src
    let blowup := 1 <<< cfg.logBlowup
    let cc1 := MultiStarkSpec.retune
      (MultiStarkSpec.compileCircuit (MultiStarkSpec.lowerSingleChip callableId act src.numVars) cfg.extDegree)
      blowup cfg.extDegree
    let evalRows := rowCount?.getD cfg.defaultEvalRows
    let origH := paddedHeight evalRows
    let origFft := circuitFftCost cc1.mainWidth cc1.stage2Width cc1.quotientDegree origH
      cfg.logBlowup cfg.extDegree
    let openedCols (cc : MultiStarkSpec.CompiledCircuit F) : Nat :=
      cc.mainWidth + cc.stage2Width + cfg.extDegree * cc.quotientDegree
    let origTotal := origFft + cfg.aggrColOps * openedCols cc1
    let slots1 := estimateCircuitSlots cfg.slotMode cc1.mainWidth (compiledCircuitNodes cc1)
      cc1.constraints.length cc1.lookups.length cfg.slotsPerLookup
    let mkReject (reason : String) : VectorizeDecision :=
      { name := src.name, chosenLanes := 1,
        origMainWidth := cc1.mainWidth, vecMainWidth := cc1.mainWidth,
        origStage2 := cc1.stage2Width, vecStage2 := cc1.stage2Width,
        origQuotient := cc1.quotientDegree, vecQuotient := cc1.quotientDegree,
        estSlots := slots1, origFft, vecFft := origFft, reason }
    if !src.wellFormed || !act.wellFormed then
      mkReject "chip not well-formed"
    else if !isZeroSilent act then
      mkReject "activated chip not zero-silent"
    else if !enablesAlreadyChecked && !Tiling.Bridge.checkChipEnables src then
      mkReject "enable booleanity check failed"
    else
      let initBest : Option (Nat × MultiStarkSpec.CompiledCircuit F × Nat × Nat × Nat) := none
      let evalCand (best : Option (Nat × MultiStarkSpec.CompiledCircuit F × Nat × Nat × Nat)) (k : Nat) :=
        let predMainWidth := k * rawMainWidth
        let predZeros := k * (act.constraints.length + 1)
        let predLookups := k * (1 + act.sends.length + act.memory.length)
        if decide (k < 2) || decide (k > maxVectorizeLanes) ||
            decide (predMainWidth > cfg.maxTotalMainWidth) ||
            decide (predMainWidth ≥ 65536) || decide (predZeros ≥ 65536) ||
            decide (predLookups ≥ 65536) then
          best
        else
          let inpK := lowerVectorizedChip callableId act src.numVars k
          let ccK := MultiStarkSpec.retune (MultiStarkSpec.compileCircuit inpK cfg.extDegree)
            blowup cfg.extDegree
          let nodesK := compiledCircuitNodes ccK
          let slotsK := estimateCircuitSlots cfg.slotMode ccK.mainWidth nodesK
            ccK.constraints.length ccK.lookups.length cfg.slotsPerLookup
          let vecH := paddedHeight (MultiStarkSpec.divCeil evalRows k)
          let vecFft := circuitFftCost ccK.mainWidth ccK.stage2Width ccK.quotientDegree vecH
            cfg.logBlowup cfg.extDegree
          let vecTotal := vecFft + cfg.aggrColOps * openedCols ccK
          let qOk := !cfg.forbidQuotientIncrease ||
            decide (ccK.quotientDegree ≤ max cc1.quotientDegree 2)
          let widthOk := decide (ccK.mainWidth ≤ cfg.maxTotalMainWidth) && decide (ccK.mainWidth < 65536)
          let wireOk :=
            decide (nodesK < 65536) &&
            decide (ccK.constraints.length < 65536) &&
            decide (ccK.lookups.length < 65536) &&
            decide (ccK.lookupGroupSize ≤ 255)
          let slotOk := decide (slotsK ≤ cfg.maxSlotCount)
          let fftOk := decide (vecTotal < origTotal)
          if qOk && widthOk && wireOk && slotOk && fftOk &&
              checkVectorize act (vectorizeChip act k src.name) k then
            match best with
            | none => some (k, ccK, slotsK, vecFft, vecTotal)
            | some (bk, _, _, _, bTotal) =>
                if decide (vecTotal < bTotal) || (vecTotal == bTotal && decide (k > bk)) then
                  some (k, ccK, slotsK, vecFft, vecTotal)
                else
                  best
          else
            best
      match cfg.candidateLanes.foldl evalCand initBest with
      | none =>
          mkReject s!"no candidate K passed slot cap ({cfg.maxSlotCount}), quotient cap, and leaf+aggr cost gain"
      | some (k, ccK, slotsK, vecFft, _) =>
          { name := src.name, chosenLanes := k,
            origMainWidth := cc1.mainWidth, vecMainWidth := ccK.mainWidth,
            origStage2 := cc1.stage2Width, vecStage2 := ccK.stage2Width,
            origQuotient := cc1.quotientDegree, vecQuotient := ccK.quotientDegree,
            estSlots := slotsK, origFft, vecFft,
            reason := s!"selected K={k} (slots={slotsK} <= {cfg.maxSlotCount})" }

/-- Run `selectChipLanes` over every ungrouped single chip in `plan.singles`, returning both
the selected `(chipName, K)` specifications (`K ≥ 2`) and full per-chip diagnostics. -/
def selectVectorizePlan {source : Circuit.System F} {id : String → Except String Nat}
    (cfg : VectorizeConfig) (plan : Grouping.Plan source id)
    (entries : List String) (callableId : String → Nat)
    (rowCounts : String → Option Nat := fun _ => none)
    (enablesAlreadyChecked : Bool := false) :
    List (String × Nat) × List VectorizeDecision :=
  let decisions := plan.singles.map fun src =>
    selectChipLanes cfg callableId src (entries.contains src.name) (rowCounts src.name)
      enablesAlreadyChecked
  let specs := decisions.filterMap fun d =>
    if d.chosenLanes ≥ 2 then some (d.name, d.chosenLanes) else none
  (specs, decisions)

/-- Automatically select and certify a `VectorizedPlan` for `plan` under `cfg`. -/
def buildAutoVectorizedPlan {source : Circuit.System F} {id : String → Except String Nat}
    (cfg : VectorizeConfig) (plan : Grouping.Plan source id)
    (entries : List String) (callableId : String → Nat)
    (rowCounts : String → Option Nat := fun _ => none) :
    Except String (VectorizedPlan source id × List VectorizeDecision) := do
  let (specs, decisions) := selectVectorizePlan cfg plan entries callableId rowCounts
  let vplan ← VectorizedPlan.build plan specs
  return (vplan, decisions)

end EligibilityPass

/-! ## 4. Executable `#guard` Smoke Tests, Negative Controls & `#print axioms` Pins -/

section PlanSmokeTests

private abbrev GF := Library.U32.Goldilocks.F

/-- A narrow 8-column leaf chip (`narrow8(a, b) → out`, activated `main_width = 10 ≤ 30`) with
boolean selector and degree-3 constraint (`isZeroSilent == true`). -/
private def narrowChip8 : Chip GF :=
  let a : ArithExpr GF := .var 0
  let b : ArithExpr GF := .var 1
  let out : ArithExpr GF := .var 2
  let t0 : ArithExpr GF := .var 3
  let t1 : ArithExpr GF := .var 4
  let t2 : ArithExpr GF := .var 5
  let t3 : ArithExpr GF := .var 6
  let sel : ArithExpr GF := .var 7
  { name := "narrow8"
    inputs := [WireValue.field 0, WireValue.field 1]
    output := WireValue.field out
    numVars := 8
    constraints :=
      [ .mul sel (.sub sel (.const 1)),
        .mul sel (.sub t0 (.mul a b)),
        .mul sel (.sub t1 (.add t0 a)),
        .mul sel (.sub t2 (.add t1 b)),
        .mul sel (.sub t3 (.add t2 (.const 1))),
        .mul sel (.sub out t3) ]
    sends := []
    memory := [] }

/-- A narrow 22-column degree-3 chip (`capped22`, activated `main_width = 24 ≤ 30`) with 26
constraints (including one degree-3 constraint so `q = 2` at `K = 1, 2, 4`) and 3 lookup calls
(`L = 4`): at `K = 4` under `.pinned`, `estSlots ≈ 255 > 194` (triggers the `< 195` GPU occupancy
cliff), so `.pinned` caps it to `K = 2` (`estSlots ≈ 127 < 195`) while `.streamed` unlocks
`K = 4` (`estSlots ≈ 75 < 195`)! -/
private def cappedChip22 : Chip GF :=
  let sel : ArithExpr GF := .var 21
  let eq1 := (List.range 20).map fun i =>
    ArithExpr.mul sel (.sub (.var (i + 1)) (.add (.var i) (.const 1)))
  let eq2 := (List.range 4).map fun i =>
    ArithExpr.mul sel (.sub (.var (i + 2)) (.add (.var i) (.const 2)))
  let deg3 : ArithExpr GF :=
    .mul sel (.sub (.var 2) (.mul (.var 0) (.var 1)))
  let sends := (List.range 3).map fun i =>
    Send.mk "narrow8" [WireValue.field (.var i), WireValue.field (.var (i + 1))]
      (WireValue.field (i + 2)) sel
  { name := "capped22"
    inputs := [WireValue.field 0]
    output := WireValue.field (.var 20)
    numVars := 22
    constraints := .mul sel (.sub sel (.const 1)) :: deg3 :: (eq1 ++ eq2)
    sends := sends
    memory := [] }

/-- A wide 34-column chip (`wide34`, activated `main_width = 36 > 30`), rejected by the
narrow-chip eligibility filter. -/
private def wideChip34 : Chip GF :=
  let sel : ArithExpr GF := .var 33
  { name := "wide34"
    inputs := [WireValue.field 0]
    output := WireValue.field (.var 1)
    numVars := 34
    constraints :=
      [ .mul sel (.sub sel (.const 1)),
        .mul sel (.sub (.var 1) (.add (.var 0) (.const 1))) ]
    sends := []
    memory := [] }

private def demoSystem : Circuit.System GF :=
  { chips := [narrowChip8, cappedChip22, wideChip34] }

private def demoId : String → Except String Nat
  | "narrow8" => .ok 0
  | "capped22" => .ok 1
  | "wide34" => .ok 2
  | s => .error s

private def demoCallableId : String → Nat
  | "narrow8" => 0
  | "capped22" => 1
  | "wide34" => 2
  | _ => 99

-- 1. Check `lowerVectorizedChip` structural widths, lookup counts, and K=1 equality.
private def narrowAct := Activation.compile narrowChip8
private def narrowVec4 := lowerVectorizedChip demoCallableId narrowAct narrowChip8.numVars 4

#guard (lowerVectorizedChip demoCallableId narrowAct narrowChip8.numVars 1 ==
  MultiStarkSpec.lowerSingleChip demoCallableId narrowAct narrowChip8.numVars) == true
#guard narrowVec4.mainWidth == 40
#guard narrowVec4.lookups.length == 4
#guard maxAirDegree narrowVec4.constraints ==
  maxAirDegree (MultiStarkSpec.lowerSingleChip demoCallableId narrowAct narrowChip8.numVars).constraints

-- 2. Check `selectChipLanes` on narrow, slot-capped (pinned vs streamed), wide, and entry chips.
private def decNarrowPinned :=
  selectChipLanes ({ slotMode := .pinned } : VectorizeConfig) demoCallableId narrowChip8 false (some 65536)
private def decCappedPinned :=
  selectChipLanes ({ slotMode := .pinned } : VectorizeConfig) demoCallableId cappedChip22 false (some 65536)
private def decCappedStreamed :=
  selectChipLanes ({ slotMode := .streamed } : VectorizeConfig) demoCallableId cappedChip22 false (some 65536)
private def decWidePinned :=
  selectChipLanes ({ slotMode := .pinned } : VectorizeConfig) demoCallableId wideChip34 false (some 65536)
private def decEntryPinned :=
  selectChipLanes ({ slotMode := .pinned } : VectorizeConfig) demoCallableId narrowChip8 true (some 65536)
private def decColdPinned :=
  selectChipLanes ({ slotMode := .pinned } : VectorizeConfig) demoCallableId narrowChip8 false (some 64)

#guard decNarrowPinned.chosenLanes == 4
#guard decNarrowPinned.estSlots < 195
#guard decNarrowPinned.vecFft < decNarrowPinned.origFft
#guard decNarrowPinned.vecQuotient ≤ decNarrowPinned.origQuotient

#guard decCappedPinned.chosenLanes == 2
#guard decCappedPinned.estSlots < 195
#guard decCappedPinned.vecFft < decCappedPinned.origFft

#guard decCappedStreamed.chosenLanes == 4
#guard decCappedStreamed.estSlots < 195
#guard decCappedStreamed.vecFft < decCappedPinned.vecFft

#guard decWidePinned.chosenLanes == 1
#guard decEntryPinned.chosenLanes == 1
#guard decColdPinned.chosenLanes == 1

-- 2b. Check `K = 8`, `K = 16`, wider `maxNarrowMainWidth`, and degree-2 `q = 1 → 2` retune unlock.
private def decNarrow8Streamed :=
  selectChipLanes
    ({ slotMode := .streamed, candidateLanes := candidateLanesForMax 8 } : VectorizeConfig)
    demoCallableId narrowChip8 false (some 65536)
private def decNarrow16Streamed :=
  selectChipLanes
    ({ slotMode := .streamed, candidateLanes := candidateLanesForMax 16 } : VectorizeConfig)
    demoCallableId narrowChip8 false (some 65536)
private def decWide60Streamed :=
  selectChipLanes
    ({ slotMode := .streamed, maxNarrowMainWidth := 60,
       candidateLanes := candidateLanesForMax 8 } : VectorizeConfig)
    demoCallableId wideChip34 false (some 65536)

#guard candidateLanesForMax 16 == [16, 8, 4, 2]
#guard candidateLanesForMax 8 == [8, 4, 2]
#guard candidateLanesForMax 4 == [4, 2]
#guard candidateLanesForMax 2 == [2]
#guard candidateLanesForMax 1 == []
#guard decNarrow8Streamed.chosenLanes == 8
#guard decNarrow8Streamed.estSlots < 195
#guard decNarrow8Streamed.vecFft < decNarrowPinned.vecFft
#guard decNarrow8Streamed.vecQuotient ≤ decNarrow8Streamed.origQuotient
#guard decNarrow16Streamed.chosenLanes == 16
#guard decNarrow16Streamed.vecMainWidth == 160
#guard decNarrow16Streamed.estSlots < 195
#guard decNarrow16Streamed.vecFft < decNarrow8Streamed.vecFft
#guard decWide60Streamed.chosenLanes == 4
#guard decWide60Streamed.estSlots < 195
#guard decWide60Streamed.vecFft < decWide60Streamed.origFft
#guard decWide60Streamed.vecQuotient ≤ 2

-- 2c. Check aggregation-priced vectorization (`aggrColOps = 12_000_000` ops/opened-col/claim):
--     at `H = 2^16` extra opened columns outweigh leaf FFT saving (`K = 1`), at `H = 2^19`
--     `K = 2` beats both `K = 1` and `K = 4`, and at `H = 2^21` `K = 4` wins cleanly.
private def decNarrowAggrLow :=
  selectChipLanes ({ slotMode := .pinned, aggrColOps := 12000000 } : VectorizeConfig)
    demoCallableId narrowChip8 false (some 65536)
private def decNarrowAggrMid :=
  selectChipLanes ({ slotMode := .pinned, aggrColOps := 12000000 } : VectorizeConfig)
    demoCallableId narrowChip8 false (some 524288)
private def decNarrowAggrHigh :=
  selectChipLanes ({ slotMode := .pinned, aggrColOps := 12000000 } : VectorizeConfig)
    demoCallableId narrowChip8 false (some 2097152)

#guard decNarrowAggrLow.chosenLanes == 1
#guard decNarrowAggrMid.chosenLanes == 2
#guard decNarrowAggrHigh.chosenLanes == 4

-- 3. End-to-end `VectorizedPlan` build, memo pack/check/lift round-trip, and negative controls.
private def demoPlanRoundTrip : Bool :=
  match Grouping.preparePlan demoSystem demoId [] with
  | .error _ => false
  | .ok basePlan =>
      match buildAutoVectorizedPlan ({ slotMode := .pinned } : VectorizeConfig)
          basePlan ["wide34"] demoCallableId (fun _ => some 65536) with
      | .error _ => false
      | .ok (vplan, _) =>
          let emptyRom : WireROM GF := ⟨[]⟩
          let mkNarrowRow (a b : GF) : WeightedRow GF :=
            let t0 := a * b
            let t1 := t0 + a
            let t2 := t1 + b
            let t3 := t2 + 1
            ⟨⟨"narrow8", [a, b, t3, t0, t1, t2, t3, 1, 1]⟩, 1⟩
          let r0 := mkNarrowRow 2 3
          let r1 := mkNarrowRow 4 5
          let r2 := mkNarrowRow 6 7
          let r3 := mkNarrowRow 8 9
          let r4 := mkNarrowRow 10 11
          let wrows : List (WeightedRow GF) :=
            [r0, ⟨r1.row, 0⟩, ⟨r2.row, 0⟩, ⟨r3.row, 0⟩, ⟨r4.row, 0⟩]
          let root : Message GF :=
            ⟨"narrow8", [WireValue.field (2 : GF), WireValue.field (3 : GF)], WireValue.field (12 : GF)⟩
          let packed := vplan.packWeightedRowsFromBase wrows
          let lifted := vplan.liftWeightedRows packed
          let badDup := match VectorizedPlan.build basePlan [("narrow8", 4), ("narrow8", 2)] with
            | .error _ => true | .ok _ => false
          let badK1 := match VectorizedPlan.build basePlan [("narrow8", 1)] with
            | .error _ => true | .ok _ => false
          let badUnknown := match VectorizedPlan.build basePlan [("missing_chip", 4)] with
            | .error _ => true | .ok _ => false
          vplan.checkValid &&
          (vplan.lanesOf "narrow8" == 4) &&
          (vplan.lanesOf "capped22" == 2) &&
          (vplan.lanesOf "wide34" == 1) &&
          (basePlan.checkMemo emptyRom root wrows == .ok ()) &&
          (vplan.checkMemo emptyRom root packed == .ok ()) &&
          (basePlan.checkMemo emptyRom root lifted == .ok ()) &&
          (vecPlanPhysicalRowCount "narrow8" packed == 2) &&
          (vplan.weightedRowCount packed == 8) &&
          decide (lifted.length ≤ vplan.weightedRowCount packed) &&
          badDup && badK1 && badUnknown

#guard demoPlanRoundTrip == true

-- 4. End-to-end `K = 8` `VectorizedPlan` build, checkValid, and 8-row -> 1-row memo round-trip.
private def demoPlanK8RoundTrip : Bool :=
  match Grouping.preparePlan demoSystem demoId [] with
  | .error _ => false
  | .ok basePlan =>
      match VectorizedPlan.build basePlan [("narrow8", 8)] with
      | .error _ => false
      | .ok vplan =>
          let emptyRom : WireROM GF := ⟨[]⟩
          let mkNarrowRow (a b : GF) : WeightedRow GF :=
            let t0 := a * b
            let t1 := t0 + a
            let t2 := t1 + b
            let t3 := t2 + 1
            ⟨⟨"narrow8", [a, b, t3, t0, t1, t2, t3, 1, 1]⟩, 1⟩
          let r0 := mkNarrowRow 2 3
          let wrows : List (WeightedRow GF) :=
            r0 :: (List.range 7).map fun i =>
              ⟨(mkNarrowRow ((i + 3 : Nat) : GF) ((i + 4 : Nat) : GF)).row, 0⟩
          let root : Message GF :=
            ⟨"narrow8", [WireValue.field (2 : GF), WireValue.field (3 : GF)], WireValue.field (12 : GF)⟩
          let packed := vplan.packWeightedRowsFromBase wrows
          let lifted := vplan.liftWeightedRows packed
          vplan.checkValid &&
          (vplan.lanesOf "narrow8" == 8) &&
          (basePlan.checkMemo emptyRom root wrows == .ok ()) &&
          (vplan.checkMemo emptyRom root packed == .ok ()) &&
          (basePlan.checkMemo emptyRom root lifted == .ok ()) &&
          (vecPlanPhysicalRowCount "narrow8" packed == 1) &&
          (vplan.weightedRowCount packed == 8)

#guard demoPlanK8RoundTrip == true

-- 5. S7-02 lane-factor cap (`K ≤ 16`): `K = 16` accepted, `K = 17` rejected by both
--    `VectorizedPlan.build` and `VectorizedPlan.checkValid` (including hand-crafted plans).
private def demoPlanK16CapCheck : Bool :=
  match Grouping.preparePlan demoSystem demoId [] with
  | .error _ => false
  | .ok basePlan =>
      let ok16 := match VectorizedPlan.build basePlan [("narrow8", 16)] with
        | .ok vplan => vplan.checkValid && (vplan.lanesOf "narrow8" == 16)
        | .error _ => false
      let rejectBuild17 := match VectorizedPlan.build basePlan [("narrow8", 17)] with
        | .error _ => true
        | .ok _ => false
      let crafted17 : VectorizedPlan demoSystem demoId :=
        { base := basePlan
          entries := [{ orig := narrowChip8, lanes := 17 }] }
      let rejectCheck17 := !crafted17.checkValid
      ok16 && rejectBuild17 && rejectCheck17

#guard demoPlanK16CapCheck == true

end PlanSmokeTests

/-- info: 'Aiur.Optimized.Vectorize.lowerVectorizedChip_row_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedChip_row_sound

/-- info: 'Aiur.Optimized.Vectorize.depth_vectorized_grouped_activated_heap_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_vectorized_grouped_activated_heap_sound_goldilocks

/-- info: 'Aiur.Optimized.Vectorize.VectorizedPlan.lanes_le_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VectorizedPlan.lanes_le_max

/-- info: 'Aiur.Optimized.Vectorize.VectorizedPlan.lanesOf_le_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VectorizedPlan.lanesOf_le_max

/-- info: 'Aiur.Optimized.Vectorize.VectorizedPlan.checkValid_rejects_gt_max' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VectorizedPlan.checkValid_rejects_gt_max

end Aiur.Optimized.Vectorize

/-! ## 4. K-Lane Upper Cap & Call-Depth-Bounded Vectorized Soundness (`S7-06`) -/

namespace Aiur.Optimized.Vectorize

open Aiur Aiur.Circuit Aiur.Optimized

/-- Maximum horizontal vectorization lane factor supported by the certified exporter and prover. -/
def maxVectorizedLanes : Nat := 16

/-- Fail-closed structural certificate for a `VectorizedPlan` enforcing both
`VectorizedPlan.checkValid` and the per-chip lane upper cap `e.lanes ≤ maxVectorizedLanes`. -/
def VectorizedPlan.checkValidLanesCapped {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (vplan : VectorizedPlan source id) : Bool :=
  vplan.checkValid && vplan.entries.all (fun e => decide (e.lanes ≤ maxVectorizedLanes))

/-- Soundness of `VectorizedPlan.checkValidLanesCapped`: implies `vplan.checkValid = true`
and `e.lanes ≤ maxVectorizedLanes` for every vectorized entry `e`. -/
theorem VectorizedPlan.checkValidLanesCapped_sound {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    {vplan : VectorizedPlan source id}
    (h : vplan.checkValidLanesCapped = true) :
    vplan.checkValid = true ∧ ∀ e ∈ vplan.entries, e.lanes ≤ maxVectorizedLanes := by
  simp only [VectorizedPlan.checkValidLanesCapped, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h

/-- Under `VectorizedPlan.checkValidLanesCapped`, every physical row has logical weight at most
`maxVectorizedLanes`, so `vplan.weightedRowCount rows ≤ rows.length * maxVectorizedLanes`. -/
theorem VectorizedPlan.weightedRowCount_le_of_lanesCapped {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    {vplan : VectorizedPlan source id}
    (hcap : vplan.checkValidLanesCapped = true)
    (rows : List (VecPlanRow F)) :
    vplan.weightedRowCount rows ≤ rows.length * maxVectorizedLanes := by
  have hlanes := (VectorizedPlan.checkValidLanesCapped_sound hcap).2
  induction rows with
  | nil => simp [VectorizedPlan.weightedRowCount]
  | cons r rest ih =>
      simp only [VectorizedPlan.weightedRowCount, List.map_cons, List.sum_cons,
        List.length_cons, Nat.succ_mul] at ih ⊢
      have hr : vplan.laneWeight r ≤ maxVectorizedLanes := by
        cases r with
        | scalar _ => simp [VectorizedPlan.laneWeight, maxVectorizedLanes]
        | vectorized row _ =>
            simp only [VectorizedPlan.laneWeight, VectorizedPlan.lanesOf]
            cases hfind : vplan.entries.find? (·.orig.name == row.chip) with
            | none => simp [maxVectorizedLanes]
            | some e => exact hlanes e (List.mem_of_find?_eq_some hfind)
      omega

/-- **Field-Generic Call-Depth-Bounded Vectorized Soundness (with exempt SCCs):**
bounded counterpart of `Modules.Prepared.depth_grouped_activated_heap_sound_bounded` for a
certified `VectorizedPlan`, returning `Generic.OpenSource.EvalFnBounded` with explicit call-depth
bound derived from `vplan.weightedRowCount rows`. -/
theorem depth_vectorized_grouped_activated_heap_sound_bounded
    {F : Type} [Field F] [DecidableEq F]
    {program : Modules.Program F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (VecPlanRow F)} {N : Nat}
    (bound : vplan.weightedRowCount rows ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    (checked : vplan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((vplan.weightedRowCount rows * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hlen : (vplan.liftWeightedRows rows).length ≤ vplan.weightedRowCount rows :=
    vplan.liftWeightedRows_length_le rows
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded compiled physical certified bits
      vplan.base activated selected valid signed rooted outside
      (hlen.trans bound) characteristic
      (vplan.checkMemo_sound hvalid checked)
      arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((vplan.liftWeightedRows rows).length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤
      (vplan.weightedRowCount rows * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth :=
    Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)) _
  exact ⟨value, heap, heval.mono hdepthLe, hrep⟩

/-- **Headline Call-Depth-Bounded End-to-End Depth + Grouped + Activated + Vectorized Goldilocks
Soundness:** bounded counterpart of `depth_vectorized_grouped_activated_heap_sound_goldilocks`
composing `prepared.depth_grouped_activated_heap_sound_bounded_goldilocks`,
`vplan.liftWeightedRows_length_le`, and `vplan.checkMemo_sound`, returning
`Generic.OpenSource.EvalFnBounded` with explicit call-depth bound derived from
`vplan.weightedRowCount rows`. -/
theorem depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks
    {program : Modules.Program Library.U32.Goldilocks.F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Library.U32.Goldilocks.F)}
    {result : Value Library.U32.Goldilocks.F}
    {wires : List (WireValue Library.U32.Goldilocks.F)}
    {output : WireValue Library.U32.Goldilocks.F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Library.U32.Goldilocks.F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (VecPlanRow Library.U32.Goldilocks.F)}
    (bound : vplan.weightedRowCount rows ≤ 2 ^ 39)
    (checked : vplan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((vplan.weightedRowCount rows * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hlen : (vplan.liftWeightedRows rows).length ≤ vplan.weightedRowCount rows :=
    vplan.liftWeightedRows_length_le rows
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      vplan.base activated selected valid signed rooted outside
      (hlen.trans bound)
      (vplan.checkMemo_sound hvalid checked)
      arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((vplan.liftWeightedRows rows).length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤
      (vplan.weightedRowCount rows * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth :=
    Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)) _
  exact ⟨value, heap, heval.mono hdepthLe, hrep⟩

/-- **Field-Generic Call-Depth-Bounded Vectorized Soundness (no exempt SCCs, `Depth.Certified`):**
any trace accepted by a certified `VectorizedPlan` over a `Depth.Certified` grouped plan for any
field `F` yields `Generic.OpenSource.EvalFnBounded` with explicit call-depth bound
`vplan.weightedRowCount rows * (compiled.circuit.inlined.maxExpandDepth + 1) + compiled.circuit.inlined.maxExpandDepth`. -/
theorem depth_vectorized_grouped_activated_heap_sound_certified_bounded
    {F : Type} [Field F] [DecidableEq F]
    {program : Modules.Program F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Depth.Certified cfg physical.system)
    {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (VecPlanRow F)} {N : Nat}
    (bound : vplan.weightedRowCount rows ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : vplan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        (vplan.weightedRowCount rows * (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hlen : (vplan.liftWeightedRows rows).length ≤ vplan.weightedRowCount rows :=
    vplan.liftWeightedRows_length_le rows
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_certified_bounded compiled physical certified
      vplan.base activated selected valid signed rooted outside
      (hlen.trans bound) characteristic
      (vplan.checkMemo_sound hvalid checked)
      arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      (vplan.liftWeightedRows rows).length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤
      vplan.weightedRowCount rows * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _
  exact ⟨value, heap, heval.mono hdepthLe, hrep⟩

#guard maxVectorizedLanes == 16

/-- info: 'Aiur.Optimized.Vectorize.VectorizedPlan.checkValidLanesCapped_sound' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VectorizedPlan.checkValidLanesCapped_sound

/-- info: 'Aiur.Optimized.Vectorize.VectorizedPlan.weightedRowCount_le_of_lanesCapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VectorizedPlan.weightedRowCount_le_of_lanesCapped

/-- info: 'Aiur.Optimized.Vectorize.depth_vectorized_grouped_activated_heap_sound_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_vectorized_grouped_activated_heap_sound_bounded

/-- info: 'Aiur.Optimized.Vectorize.depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks

/-- info: 'Aiur.Optimized.Vectorize.depth_vectorized_grouped_activated_heap_sound_certified_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_vectorized_grouped_activated_heap_sound_certified_bounded

end Aiur.Optimized.Vectorize
