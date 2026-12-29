import Aiur.Optimized.Propagation

/-!
# Certified Selective Degree-2 Lookup-Argument Materialization (`MaterializeLookupArgs`)

After `LookupMerging` (which may introduce degree-2 lookup arguments via branch
output substitution or non-uniform branch merges) and `Propagation`, a single
degree-2 lookup argument can poison `lookup_groups::retune` from `g = 4` down to
`g = 3` or `g = 2`, inflating stage-2 LogUp columns and FFT cost.

This pass selectively introduces fresh witness columns `w_j = base + j` with
equality constraints `w_j - e_j = 0` (degree 2, never increasing `maxConstraintDegree`)
and replaces exact occurrences of `e_j` inside lookup arguments (`output`, `sends.args`,
`memory.address`, `memory.value`) with `.var (base + j)`.

Selection uses a greedy lookup-completion prefix sweep scored by the exact
MultiSTARK v7 (`extDeg = 5`, `blowup = 4`) combined `K = 1` + `K = 12` retune
cost key, shared directly with `LookupMerging.runWithControl` (`effectiveCostKey`)
so `LookupMerging` can look ahead through post-propagation materialization.

Soundness and completeness (`materializeBatch_equiv`) hold unconditionally for
any well-formed chip and any list of in-bounds expressions, using only standard
axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Aiur.Optimized.MaterializeLookupArgs

open Aiur.Circuit

variable {F : Type} [Field F] [DecidableEq F]

/-! ## 1. Certified Batch Materialization -/

private def findIdxAux (es : List (ArithExpr F)) (p : ArithExpr F) (offset : Nat) : Option Nat :=
  match es with
  | [] => none
  | e :: rest => if e == p then some offset else findIdxAux rest p (offset + 1)

omit [Field F] in
private theorem findIdxAux_some {es : List (ArithExpr F)} {p : ArithExpr F}
    {offset j : Nat} (h : findIdxAux es p offset = some j) :
    offset ≤ j ∧ es[j - offset]? = some p := by
  induction es generalizing offset with
  | nil => simp [findIdxAux] at h
  | cons e rest ih =>
    simp only [findIdxAux] at h
    split at h
    · rename_i heq
      injection h with hj
      subst hj
      exact ⟨Nat.le_refl _, by simpa [Nat.sub_self] using (Polynomial.beq_eq e p).mp heq⟩
    · obtain ⟨hle, hget⟩ := ih h
      have hsub : j - offset = (j - (offset + 1)) + 1 := by omega
      exact ⟨by omega, by simpa [hsub] using hget⟩

def replaceExpr (base : Nat) (es : List (ArithExpr F)) (p : ArithExpr F) : ArithExpr F :=
  match findIdxAux es p 0 with
  | some j => .var (base + j)
  | none => p

def materializeBatch (chip : Chip F) (es : List (ArithExpr F)) : Chip F :=
  let base := chip.numVars
  let rep := replaceExpr base es
  let eqs := es.zipIdx.map fun (e, j) => .sub (.var (base + j)) e
  { chip with
    numVars := base + es.length
    output := chip.output.map rep
    constraints := chip.constraints ++ eqs
    sends := chip.sends.map fun send =>
      { send with args := send.args.map (WireValue.map rep) }
    memory := chip.memory.map fun lookup =>
      { lookup with
        address := rep lookup.address
        value := lookup.value.map rep } }

omit [Field F] in
theorem materializeBatch_name (chip : Chip F) (es : List (ArithExpr F)) :
    (materializeBatch chip es).name = chip.name := rfl

omit [Field F] in
theorem materializeBatch_inputTypes (chip : Chip F) (es : List (ArithExpr F)) :
    (materializeBatch chip es).inputs.map WireValue.type = chip.inputs.map WireValue.type := rfl

omit [Field F] in
theorem materializeBatch_outputType (chip : Chip F) (es : List (ArithExpr F)) :
    (materializeBatch chip es).output.type = chip.output.type := by
  simp [materializeBatch, WireValue.map]

omit [Field F] [DecidableEq F] in
private theorem inBounds_vars {n : Nat} {p : ArithExpr F}
    (h : p.inBounds n = true) : ∀ v ∈ Polynomial.vars p, v < n := by
  induction p with
  | const _ => simp [Polynomial.vars]
  | var v =>
    simpa [Polynomial.vars, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at h
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ha h.1 v hv
    · exact hb h.2 v hv

private theorem mem_zipIdx_of_getElem? {α : Type} {xs : List α} {j : Nat} {x : α}
    (h : xs[j]? = some x) : (x, j) ∈ xs.zipIdx := by
  have go : ∀ (ys : List α) (off k : Nat), ys[k]? = some x → (x, off + k) ∈ ys.zipIdx off := by
    intro ys
    induction ys with
    | nil => intro off k hk; simp at hk
    | cons y rest ih =>
      intro off k hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        simp [List.zipIdx_cons]
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        have hrec := ih (off + 1) k' hk
        have heq : off + 1 + k' = off + (k' + 1) := by omega
        rw [heq] at hrec
        exact List.mem_cons_of_mem _ hrec
  simpa using go xs 0 j h

private theorem getElem?_of_mem_zipIdx {α : Type} {xs : List α} {j : Nat} {x : α}
    (h : (x, j) ∈ xs.zipIdx) : xs[j]? = some x := by
  obtain ⟨_, hlt, hval⟩ := List.mem_zipIdx h
  simp only [Nat.zero_add, Nat.sub_zero] at hlt hval
  rw [List.getElem?_eq_getElem hlt]
  exact congrArg some hval.symm

theorem materializeBatch_equiv (chip : Chip F) (es : List (ArithExpr F))
    (hwf : chip.wellFormed = true)
    (hes : ∀ e ∈ es, e.inBounds chip.numVars = true) :
    chip.Equivalent (materializeBatch chip es) := by
  have hvars_chip := chip.wellFormed_variables hwf
  have hvars_es : ∀ e ∈ es, ∀ v ∈ Polynomial.vars e, v < chip.numVars :=
    fun e he => inBounds_vars (hes e he)
  constructor
  · -- Forward: `chip.Refines (materializeBatch chip es)`
    intro rom a hvalid
    let b : Witness → F := fun v =>
      if v < chip.numVars then a v
      else match es[v - chip.numVars]? with
        | some e => e.denote a
        | none => 0
    have hagree_lt : ∀ p : ArithExpr F, (∀ v ∈ Polynomial.vars p, v < chip.numVars) →
        p.denote b = p.denote a := by
      intro p hp
      apply Polynomial.denote_congr
      intro v hv
      simp [b, hp v hv]
    have hagree_chip := chip.agree (a := b) (b := a)
      (fun v hv => by simp [b, hvars_chip v hv]) rom
    have hrep : ∀ p : ArithExpr F, (∀ v ∈ Polynomial.vars p, v < chip.numVars) →
        (replaceExpr chip.numVars es p).denote b = p.denote a := by
      intro p hp
      unfold replaceExpr
      cases hfind : findIdxAux es p 0 with
      | none => exact hagree_lt p hp
      | some j =>
        obtain ⟨_, hget⟩ := findIdxAux_some hfind
        simp only [Nat.sub_zero] at hget
        have hnotlt : ¬ (chip.numVars + j < chip.numVars) := by omega
        simp [Scalar.Circuit.ArithExpr.denote, b, hnotlt, hget]
    refine ⟨b, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hagree_chip.1.mpr hvalid |>.1 p hp
        · obtain ⟨⟨e, j⟩, hmem, rfl⟩ := List.mem_map.mp hp
          have hget := getElem?_of_mem_zipIdx hmem
          have he_mem : e ∈ es := List.mem_of_getElem? hget
          have hnotlt : ¬ (chip.numVars + j < chip.numVars) := by omega
          change b (chip.numVars + j) - e.denote b = 0
          rw [hagree_lt e (hvars_es e he_mem)]
          simp [b, hnotlt, hget]
      · intro lookup hlookup
        obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hlookup
        have hmem_valid := (hagree_chip.1.mpr hvalid).2 orig horig
        have haddr_vars : ∀ v ∈ Polynomial.vars orig.address, v < chip.numVars := fun v hv =>
          hvars_chip v (List.mem_flatMap.mpr ⟨orig.address, by
            simp only [Chip.expressions, List.mem_append]
            exact Or.inr (List.mem_flatMap.mpr ⟨orig, horig, by simp⟩), hv⟩)
        have hval_vars : ∀ p ∈ orig.value.words, ∀ v ∈ Polynomial.vars p, v < chip.numVars :=
          fun p hp v hv => hvars_chip v (List.mem_flatMap.mpr ⟨p, by
            simp only [Chip.expressions, List.mem_append]
            exact Or.inr (List.mem_flatMap.mpr ⟨orig, horig, by simp [hp]⟩), hv⟩)
        have haddr : (replaceExpr chip.numVars es orig.address).denote b = orig.address.denote b := by
          rw [hrep orig.address haddr_vars, hagree_lt orig.address haddr_vars]
        have hval : (orig.value.map (replaceExpr chip.numVars es)).map (ArithExpr.denote b) =
            orig.value.map (ArithExpr.denote b) := by
          rw [WireValue.map_map]
          apply WireValue.map_congr
          intro p hp
          simp only [Function.comp_def, hrep p (hval_vars p hp), hagree_lt p (hval_vars p hp)]
        simpa only [MemoryLookup.Valid, haddr, hval] using hmem_valid
    · have hout_vars : ∀ p ∈ chip.output.words, ∀ v ∈ Polynomial.vars p, v < chip.numVars :=
        fun p hp v hv => hvars_chip v (List.mem_flatMap.mpr ⟨p, by
          simp only [Chip.expressions, List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inr hp))), hv⟩)
      have hout : (chip.output.map (replaceExpr chip.numVars es)).map (ArithExpr.denote b) =
          chip.output.map (ArithExpr.denote a) := by
        rw [WireValue.map_map]
        apply WireValue.map_congr
        intro p hp
        exact hrep p (hout_vars p hp)
      have hin : chip.inputs.map (WireValue.map b) = chip.inputs.map (WireValue.map a) := by
        have hconc := hagree_chip.2.1
        simp only [Chip.conclusion, Message.mk.injEq] at hconc
        exact hconc.2.1
      simp only [materializeBatch, Chip.conclusion, hin, hout]
    · suffices hreq : (materializeBatch chip es).requirements b = chip.requirements a by
        rw [hreq]
      rw [← hagree_chip.2.2]
      simp only [materializeBatch, Chip.requirements, List.filterMap_map]
      apply List.filterMap_congr
      · rfl
      · intro send hsend
        simp only [Function.comp_def]
        split
        · congr 1
          simp only [Send.message]
          congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro wire hwire
          simp only [Function.comp_def, WireValue.map_map]
          apply WireValue.map_congr
          intro p hp
          have hp_vars : ∀ v ∈ Polynomial.vars p, v < chip.numVars := fun v hv =>
            hvars_chip v (List.mem_flatMap.mpr ⟨p, by
              simp only [Chip.expressions, List.mem_append]
              exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨send, hsend,
                List.mem_append_left _ (List.mem_cons_of_mem _
                  (List.mem_flatMap.mpr ⟨wire, hwire, hp⟩))⟩)), hv⟩)
          simp only [hrep p hp_vars, hagree_lt p hp_vars]
        · rfl
  · -- Backward: `(materializeBatch chip es).Refines chip`
    intro rom b hvalid
    have hrep : ∀ p : ArithExpr F, (replaceExpr chip.numVars es p).denote b = p.denote b := by
      intro p
      unfold replaceExpr
      cases hfind : findIdxAux es p 0 with
      | none => rfl
      | some j =>
        obtain ⟨_, hget⟩ := findIdxAux_some hfind
        simp only [Nat.sub_zero] at hget
        have hmem_zip : (p, j) ∈ es.zipIdx := mem_zipIdx_of_getElem? hget
        have hmem_eq : ArithExpr.sub (.var (chip.numVars + j)) p ∈ (materializeBatch chip es).constraints :=
          List.mem_append_right _ (List.mem_map.mpr ⟨(p, j), hmem_zip, rfl⟩)
        have hzero := hvalid.1 _ hmem_eq
        simp only [Scalar.Circuit.ArithExpr.denote] at hzero ⊢
        exact sub_eq_zero.mp hzero
    refine ⟨b, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro p hp
        exact hvalid.1 p (List.mem_append_left _ hp)
      · intro lookup hlookup
        have hmem := hvalid.2 _ (List.mem_map.mpr ⟨lookup, hlookup, rfl⟩)
        have hval : (lookup.value.map (replaceExpr chip.numVars es)).map (ArithExpr.denote b) =
            lookup.value.map (ArithExpr.denote b) := by
          rw [WireValue.map_map]
          apply WireValue.map_congr
          intro p _
          exact hrep p
        simpa only [MemoryLookup.Valid, hrep lookup.address, hval] using hmem
    · have hout : (chip.output.map (replaceExpr chip.numVars es)).map (ArithExpr.denote b) =
          chip.output.map (ArithExpr.denote b) := by
        rw [WireValue.map_map]
        apply WireValue.map_congr
        intro p _
        exact hrep p
      simp only [materializeBatch, Chip.conclusion, hout]
    · suffices hreq : (materializeBatch chip es).requirements b = chip.requirements b by
        rw [hreq]
      simp only [materializeBatch, Chip.requirements, List.filterMap_map]
      apply List.filterMap_congr
      · rfl
      · intro send _
        simp only [Function.comp_def]
        split
        · congr 1
          simp only [Send.message]
          congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro wire _
          simp only [Function.comp_def, WireValue.map_map]
          apply WireValue.map_congr
          intro p _
          exact hrep p
        · rfl

/-! ## 2. Exact MultiSTARK v7 Retune Cost Model (Shared with `LookupMerging`) -/

private def divCeilNat (a b : Nat) : Nat :=
  let b' := max b 1
  (a + b' - 1) / b'

private def nextPow2Nat (n : Nat) : Nat :=
  if n = 0 then 0
  else if n ≤ 1 then 1
  else 2 ^ (Nat.log2 (n - 1) + 1)

private def chunkLogupDeg (degs : List (Nat × Nat)) : Nat :=
  let sumP := (degs.map Prod.snd).sum
  let prod := sumP + 1
  let mult := degs.foldl (fun acc (md, pd) => max acc (md + sumP - pd)) 0
  max prod mult

private def minHeapPushAux (a : Array Nat) (idx : Nat) : Array Nat :=
  if h : idx > 0 then
    let parent := (idx - 1) / 2
    if a[idx]?.getD 0 < a[parent]?.getD 0 then
      minHeapPushAux (a.swapIfInBounds idx parent) parent
    else a
  else a
termination_by idx
decreasing_by omega

private def minHeapPush (a : Array Nat) (v : Nat) : Array Nat :=
  let a' := a.push v
  minHeapPushAux a' (a'.size - 1)

private def minHeapSiftDown (a : Array Nat) (idx : Nat) : Array Nat :=
  let n := a.size
  let l := 2 * idx + 1
  if hl : l < n then
    let r := l + 1
    let vl := a[l]!
    let best := if r < n && a[r]! < vl then r else l
    if a[best]! < a[idx]?.getD 0 then
      minHeapSiftDown (a.swapIfInBounds idx best) best
    else a
  else a
termination_by a.size - idx
decreasing_by
  simp only [Array.size_swapIfInBounds]
  have h1 : idx < best := by dsimp [best, r, l]; split <;> omega
  have h2 : idx < a.size := by omega
  exact Nat.sub_lt_sub_left h2 h1

private def minHeapPop (a : Array Nat) : Array Nat :=
  if a.size ≤ 1 then #[]
  else
    let last := a.back!
    minHeapSiftDown (a.pop.set! 0 last) 0

private def allDegsUniform : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | d0 :: rest => if rest.all (· == d0) then some d0 else none

/-- Exact `O(N · K · log N)` state-grouped balanced lookup chunking matching
`crates/aiur/src/trace/stark/lookup_groups.rs` (`balanced_lookup_order`) and
`Aiur.MultiStarkSpec.balancedLookupOrder`. -/
def balancedLogupMaxDeg (degs : List (Nat × Nat)) (groupSize : Nat) : Nat := Id.run do
  let n := degs.length
  if n == 0 then return 1
  let g := max groupSize 1
  if n ≤ 1 || g ≤ 1 then
    return degs.foldl (fun acc d => max acc (chunkLogupDeg [d])) 1
  if let some d0 := allDegsUniform degs then
    return chunkLogupDeg (List.replicate (min n g) d0)
  let numChunks := divCeilNat n g
  let rem := n % g
  let indexed := (degs.zipIdx).mergeSort fun a b =>
    if a.1.2 != b.1.2 then a.1.2 > b.1.2
    else if a.1.1 != b.1.1 then a.1.1 > b.1.1
    else a.2 ≤ b.2
  let mut stateHeaps : Std.HashMap (Bool × Nat × Nat × Nat × Nat) (Array Nat) := {}
  if rem == 0 then
    stateHeaps := stateHeaps.insert (true, 0, 0, g, g) (Array.range numChunks)
  else
    if numChunks > 1 then
      stateHeaps := stateHeaps.insert (true, 0, 0, g, g) (Array.range (numChunks - 1))
    stateHeaps := stateHeaps.insert (true, 0, 0, rem, rem) #[numChunks - 1]
  let mut worst := 1
  for (d, _) in indexed do
    let (md, pd) := d
    let mut found := false
    let mut bestKey : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
    let mut bestSt : Bool × Nat × Nat × Nat × Nat := (true, 0, 0, 0, 0)
    let mut bestB : Nat := 0
    let mut bestNewSum : Nat := 0
    let mut bestNewW : Nat := 0
    for (st, heap) in stateHeaps.toList do
      if !heap.isEmpty then
        let (isEmp, sP, w, cap, _) := st
        let b := heap[0]!
        let newSum := sP + pd
        let prod := newSum + 1
        let newW := if isEmp then md else max (md + sP) (w + pd)
        let key := (max prod newW, newSum, cap, b)
        if !found ||
            key.1 < bestKey.1 ||
            (key.1 == bestKey.1 &&
              (key.2.1 < bestKey.2.1 ||
                (key.2.1 == bestKey.2.1 &&
                  (key.2.2.1 < bestKey.2.2.1 ||
                    (key.2.2.1 == bestKey.2.2.1 && key.2.2.2 < bestKey.2.2.2))))) then
          found := true
          bestKey := key
          bestSt := st
          bestB := b
          bestNewSum := newSum
          bestNewW := newW
    let popped := minHeapPop (stateHeaps.getD bestSt #[])
    if popped.isEmpty then
      stateHeaps := stateHeaps.erase bestSt
    else
      stateHeaps := stateHeaps.insert bestSt popped
    worst := max worst (max (bestNewSum + 1) bestNewW)
    let (_, _, _, cap, remCap) := bestSt
    if remCap > 1 then
      let nextSt := (false, bestNewSum, bestNewW, cap, remCap - 1)
      let nextHeap := minHeapPush (stateHeaps.getD nextSt #[]) bestB
      stateHeaps := stateHeaps.insert nextSt nextHeap
  return worst

private def fftCostFor (stage2 quotient : Nat) (blowup : Nat := 4) (extDeg : Nat := 5) :
    Nat × Nat × Nat × Nat :=
  let logQ := Nat.log2 quotient
  let logB := Nat.log2 blowup
  let qd := quotient * extDeg
  let trace := (blowup + 1) * stage2
  let slope := (blowup + 1) * (stage2 + qd)
  let intercept := qd * (logQ + blowup * logB)
  let one := trace + qd * (max logQ 1 + blowup * max logB 1)
  let two := slope + intercept
  (one, two, slope, intercept)

private def costNoWorse (a b : Nat × Nat × Nat × Nat) : Bool :=
  a.1 ≤ b.1 && a.2.1 ≤ b.2.1 && a.2.2.1 ≤ b.2.2.1

private def costScoreLt (a b : Nat × Nat × Nat × Nat) : Bool :=
  a.2.2.1 < b.2.2.1 ||
    (a.2.2.1 == b.2.2.1 &&
      (a.2.2.2 < b.2.2.2 || (a.2.2.2 == b.2.2.2 && a.1 < b.1)))

def retuneShape (userMax : Nat) (degs : List (Nat × Nat))
    (blowup : Nat := 4) (extDeg : Nat := 5) : Nat × Nat :=
  let n := degs.length
  let initMaxDeg := max userMax (balancedLogupMaxDeg degs 1)
  let initQ := nextPow2Nat (max initMaxDeg 2 - 1)
  let initS2 := max (divCeilNat n 1) 1 * extDeg
  let initCost := fftCostFor initS2 initQ blowup extDeg
  let maxGroup := max 1 (min n 8)
  let (_, bestS2, bestQ) := (List.range maxGroup).foldl (fun (bestCost, bestS2, bestQ) g0 =>
    let g := g0 + 1
    let maxD := max userMax (balancedLogupMaxDeg degs g)
    let q := nextPow2Nat (max maxD 2 - 1)
    if q > blowup then (bestCost, bestS2, bestQ)
    else
      let s2 := max (divCeilNat n g) 1 * extDeg
      let c := fftCostFor s2 q blowup extDeg
      if costNoWorse c bestCost && costScoreLt c bestCost then (c, s2, q)
      else (bestCost, bestS2, bestQ)) (initCost, initS2, initQ)
  (bestS2, bestQ)

abbrev CostKey := Nat × Nat × Nat × Nat × Nat

def costKeyLt (a b : CostKey) : Bool :=
  a.1 < b.1 ||
    (a.1 == b.1 &&
      (a.2.1 < b.2.1 ||
        (a.2.1 == b.2.1 &&
          (a.2.2.1 < b.2.2.1 ||
            (a.2.2.1 == b.2.2.1 &&
              (a.2.2.2.1 < b.2.2.2.1 ||
                (a.2.2.2.1 == b.2.2.2.1 && a.2.2.2.2 < b.2.2.2.2)))))))

/-- Combined `K = 1` scalar + `K = 12` multi-lane MultiSTARK v7 (`extDeg = 5`,
`blowup = 4`) cost key from pre-extracted `(userMax, baseDegs)`. -/
def costKeyFromDegs (numVars w1Saved userMax : Nat) (baseDegs : List (Nat × Nat)) : CostKey :=
  let (s2_1, q_1) := retuneShape userMax baseDegs 4 5
  let lookups := baseDegs.length - 1
  -- Only evaluate `K = 12` multi-lane retune on chips narrow enough to vectorize
  -- (`numVars ≤ 105 && lookups ≤ 48`); wider 1-lane chips (`f494`, `read_addr32`,
  -- cold grouped members) always deploy at `K = 1` and should optimize for `K = 1`.
  let (s2_12, q_12) :=
    if numVars ≤ 105 && lookups ≤ 48 then
      retuneShape userMax (List.replicate 12 baseDegs).flatten 4 5
    else (12 * s2_1, q_1)
  let w1Eff := numVars - w1Saved
  let totalColSlope1 := w1Eff + s2_1 + 5 * q_1
  let totalColSlope12 := 12 * w1Eff + s2_12 + 5 * q_12
  -- Weight `K = 12` multi-lane slope 9:1 over `K = 1` scalar slope so partial
  -- materialization never exploits a `K = 1` remainder bucket while hurting
  -- vectorized lanes, while genuine multi-lane ties (e.g. `f135`) still resolve
  -- cleanly toward lower scalar cost.
  let score := 3 * totalColSlope12 + 4 * totalColSlope1
  (score, q_12, s2_12, lookups, w1Eff)

private structure LookupDegInfo where
  enDeg : Nat
  origArgDeg : Nat
  cleanArgDeg : Nat
  depIndices : Array Nat
  deriving Inhabited

/-- Extract `(userMax, lookupInfos, uniqueDeg2Exprs)` for `chip`. Only
expressions with `degree == 2` and `inBounds chip.numVars` are eligible for
materialization (adding degree-2 equality constraints `w - e = 0`). -/
private def analyzeChipDeg2 (chip : Chip F) :
    Nat × Array LookupDegInfo × Array (ArithExpr F) := Id.run do
  let userMax := max 2 (chip.constraints.foldl (fun acc p => max acc p.degree) 0)
  let mut uniqueEs : Array (ArithExpr F) := #[]
  let mut infos : Array LookupDegInfo := Array.emptyWithCapacity (1 + chip.sends.length + chip.memory.length)
  let addWords (enDeg initDeg : Nat) (ws : List (ArithExpr F))
      (uniqueEs : Array (ArithExpr F)) : LookupDegInfo × Array (ArithExpr F) := Id.run do
    let mut ues := uniqueEs
    let mut deps : Array Nat := #[]
    let mut origDeg := initDeg
    let mut cleanDeg := initDeg
    for p in ws do
      let d := p.degree
      origDeg := max origDeg d
      if d == 2 && p.inBounds chip.numVars then
        cleanDeg := max cleanDeg 1
        let idx ← match ues.findIdx? (· == p) with
          | some i => pure i
          | none =>
            let i := ues.size
            ues := ues.push p
            pure i
        if !deps.contains idx then
          deps := deps.push idx
      else
        cleanDeg := max cleanDeg d
    ({ enDeg, origArgDeg := origDeg, cleanArgDeg := cleanDeg, depIndices := deps }, ues)
  let recvInit := if chip.inputs.any (fun w => !w.words.isEmpty) then 1 else 0
  let (recvInfo, ues) := addWords 1 recvInit chip.output.words uniqueEs
  uniqueEs := ues
  infos := infos.push recvInfo
  for s in chip.sends do
    let enDeg := if s.enable == .const 0 then 0 else max 1 s.enable.degree
    let resDeg := if s.result.words.isEmpty then 0 else 1
    let ws := s.args.flatMap WireValue.words
    let (info, ues') := addWords enDeg resDeg ws uniqueEs
    uniqueEs := ues'
    infos := infos.push info
  for m in chip.memory do
    let enDeg := if m.enable == .const 0 then 0 else max 1 m.enable.degree
    let ws := m.address :: m.value.words
    let (info, ues') := addWords enDeg 0 ws uniqueEs
    uniqueEs := ues'
    infos := infos.push info
  (userMax, infos, uniqueEs)

/-- Greedy lookup-completion prefix sweep selecting the subset of degree-2
lookup-argument expressions that minimizes the v7 combined `K=1` + `K=12`
`CostKey`. Returns `(selectedExprs, bestCostKey)`. -/
def planMaterialize (chip : Chip F) (w1Saved : Nat := 0) :
    List (ArithExpr F) × CostKey := Id.run do
  let (userMax, infos, uniqueEs) := analyzeChipDeg2 chip
  let origDegs := infos.toList.map fun info => (info.enDeg, info.origArgDeg)
  let origKey := costKeyFromDegs chip.numVars w1Saved userMax origDegs
  if uniqueEs.isEmpty then
    return ([], origKey)
  -- Frequency of each unique deg-2 expression across lookups (tie-breaker favoring shared exprs).
  let mut freq : Array Nat := Array.replicate uniqueEs.size 0
  for info in infos do
    for idx in info.depIndices do
      freq := freq.modify idx (· + 1)
  let maxMat : Nat := 64
  let maxEvals : Nat := 40
  let mut chosen : Array Bool := Array.replicate uniqueEs.size false
  let mut ordered : Array (ArithExpr F) := #[]
  let mut bestKey := origKey
  let mut bestPrefixLen : Nat := 0
  let mut evals : Nat := 0
  let evalChosen (ch : Array Bool) (added : Nat) : CostKey :=
    let degs := infos.toList.map fun info =>
      let allCured := info.depIndices.all fun idx => ch[idx]!
      (info.enDeg, if allCured then info.cleanArgDeg else info.origArgDeg)
    costKeyFromDegs (chip.numVars + added) w1Saved userMax degs
  -- Iteratively cure the cheapest remaining lookup (fewest unchosen deg-2 exprs).
  let mut done := false
  while !done && ordered.size < maxMat && evals < maxEvals do
    let mut bestLk : Option Nat := none
    let mut bestNeed : Nat := 0
    let mut bestShare : Nat := 0
    for i in List.range infos.size do
      let info := infos[i]!
      if !info.depIndices.isEmpty then
        let mut need : Nat := 0
        let mut share : Nat := 0
        for idx in info.depIndices do
          if !chosen[idx]! then
            need := need + 1
            share := share + freq[idx]!
        if need > 0 then
          match bestLk with
          | none => bestLk := some i; bestNeed := need; bestShare := share
          | some _ =>
            if need < bestNeed || (need == bestNeed && share > bestShare) then
              bestLk := some i; bestNeed := need; bestShare := share
    match bestLk with
    | none => done := true
    | some i =>
      if ordered.size + bestNeed > maxMat then
        done := true
      else
        for idx in infos[i]!.depIndices do
          if !chosen[idx]! then
            chosen := chosen.set! idx true
            ordered := ordered.push (uniqueEs[idx]?.getD (.const 0))
        evals := evals + 1
        let k := evalChosen chosen ordered.size
        if costKeyLt k bestKey then
          bestKey := k
          bestPrefixLen := ordered.size
  -- Also test full materialization when all deg-2 exprs fit within `maxMat`.
  if uniqueEs.size ≤ maxMat && ordered.size < uniqueEs.size then
    let mut allChosen := chosen
    let mut allOrd := ordered
    for idx in List.range uniqueEs.size do
      if !allChosen[idx]! then
        allChosen := allChosen.set! idx true
        allOrd := allOrd.push (uniqueEs[idx]?.getD (.const 0))
    let k := evalChosen allChosen allOrd.size
    if costKeyLt k bestKey then
      bestKey := k
      ordered := allOrd
      bestPrefixLen := allOrd.size
  return (ordered.toList.take bestPrefixLen, bestKey)

/-- Effective v7 cost key for `chip` looking ahead through selective degree-2
lookup-argument materialization (used by `LookupMerging.runWithControl`). -/
def effectiveCostKey (chip : Chip F) (w1Saved : Nat := 0) : CostKey :=
  (planMaterialize chip w1Saved).2

/-- Certified selective degree-2 lookup-argument materialization pass.
Returns `(checked, matAssigns)` where `matAssigns` lists the materialized
expressions (in pre-pass physical column coordinates) for trace replay. -/
def run (chip : Chip F) (hwf : chip.wellFormed = true) :
    Propagation.Checked chip × List (ArithExpr F) :=
  let (rawEs, _) := planMaterialize chip 0
  let es := rawEs.filter (·.inBounds chip.numVars)
  if es.isEmpty then
    (.identity chip, [])
  else
    let hes : ∀ e ∈ es, e.inBounds chip.numVars = true := by
      intro e he
      exact (List.mem_filter.mp he).2
    let target := materializeBatch chip es
    ({ chip := target
       equivalent := materializeBatch_equiv chip es hwf hes
       name_eq := materializeBatch_name chip es
       inputTypes := materializeBatch_inputTypes chip es
       outputType := materializeBatch_outputType chip es }, es)

end Aiur.Optimized.MaterializeLookupArgs
