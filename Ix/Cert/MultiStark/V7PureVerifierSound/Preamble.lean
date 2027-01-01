import Ix.Cert.MultiStark.V7PureVerifier
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound

/-! # Protocol `v7` & `v7-zk` Batch-Preamble & Closure-Pair Guard Theorems (`Ix.Cert.MultiStark.V7PureVerifierSound.Preamble`)

Executed batch-preamble guard extraction (`v7BatchPreambleOkWith_sound`), closure-pair validation
(`checkClosurePairsV7_sound`), per-batch bounds (`v7BatchBounds`,
`v7BatchPreambleOkWith_within_v7BatchBounds`, `lenBound_v7BatchBounds_eq`), and unconditional
rectangular item-length budget discharge (`v7BatchPreambleOkWith_rectBudget` and corollaries).
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.V7PureVerifierSound

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Exec.Stark
open Cryptix.Merkle.Blake2b8Way
open MultiStark.V7.PureVerifierV7

/-! ## 3. Executed Batch-Preamble Guard Extraction (`v7BatchPreambleOkWith`) -/

/-- Pure functional version of the inner per-shard accumulation loop in `v7BatchPreambleOkWith`,
proved equivalent to the `Id.run do` loop below. -/
private def v7ShardLoopSpec (policy : V7RomPolicy) (minLogDegree maxLogDeg : Nat)
    (sys : System Goldilocks Digest64) (h : ShardHeader Goldilocks Digest64) :
    List (Nat × Nat) → Nat × Nat × Nat × Nat → Option (Nat × Nat × Nat × Nat)
  | [], st => some st
  | (ci, pos) :: rest, (flb, wr, ur, ulr) =>
    let ld := h.logDegrees.getD pos 0
    if ld < minLogDegree || ld > maxLogDeg then none
    else
      let c := sys.circuits.getD ci default
      let height := 1 <<< ld
      if c.preprocessedHeight != 0 && c.preprocessedHeight != height then none
      else
        let w := max 1 (policy.circuitRowWeight c)
        let wr1 := wr + height * w
        if wr1 > MAX_BATCH_ROWS then none
        else
          let ur1 := ur + height
          let ulr1 := ulr + height * c.graph.lookups.size
          let flb1 := flb + height * max c.graph.lookups.size 1
          if flb1 ≥ Goldilocks.order then none
          else v7ShardLoopSpec policy minLogDegree maxLogDeg sys h rest (flb1, wr1, ur1, ulr1)

private theorem v7ShardLoopSpec_sound (policy : V7RomPolicy) (minLogDegree maxLogDeg : Nat)
    (sys : System Goldilocks Digest64) (h : ShardHeader Goldilocks Digest64)
    (xs : List (Nat × Nat)) (flb wr ur ulr flb' wr' ur' ulr' : Nat)
    (hspec : v7ShardLoopSpec policy minLogDegree maxLogDeg sys h xs (flb, wr, ur, ulr) =
      some (flb', wr', ur', ulr')) :
    (∀ p ∈ xs,
      minLogDegree ≤ h.logDegrees.getD p.2 0 ∧
      h.logDegrees.getD p.2 0 ≤ maxLogDeg ∧
      ((sys.circuits.getD p.1 default).preprocessedHeight = 0 ∨
       (sys.circuits.getD p.1 default).preprocessedHeight = 2 ^ h.logDegrees.getD p.2 0)) ∧
    flb' = flb + (xs.map fun p =>
      2 ^ h.logDegrees.getD p.2 0 * max (sys.circuits.getD p.1 default).graph.lookups.size 1).sum ∧
    wr' = wr + (xs.map fun p =>
      2 ^ h.logDegrees.getD p.2 0 * max 1 (policy.circuitRowWeight (sys.circuits.getD p.1 default))).sum ∧
    ur' = ur + (xs.map fun p => 2 ^ h.logDegrees.getD p.2 0 * 1).sum ∧
    ulr' = ulr + (xs.map fun p =>
      2 ^ h.logDegrees.getD p.2 0 * (sys.circuits.getD p.1 default).graph.lookups.size).sum ∧
    (xs ≠ [] → wr' ≤ MAX_BATCH_ROWS ∧ flb' < Goldilocks.order) := by
  induction xs generalizing flb wr ur ulr with
  | nil =>
    cases hspec
    exact ⟨(fun _ hp => nomatch hp), by simp, by simp, by simp, by simp, (fun hne => absurd rfl hne)⟩
  | cons p rest ih =>
    rcases p with ⟨ci, pos⟩
    unfold v7ShardLoopSpec at hspec
    dsimp only at hspec
    split at hspec; · cases hspec
    rename_i hldBad
    split at hspec; · cases hspec
    rename_i hprepBad
    split at hspec; · cases hspec
    rename_i hwrBad
    split at hspec; · cases hspec
    rename_i hflbBad
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_and,
      Decidable.not_not] at hldBad hprepBad
    have hpow : 1 <<< h.logDegrees.getD pos 0 = 2 ^ h.logDegrees.getD pos 0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    obtain ⟨hrestAll, hflbEq, hwrEq, hurEq, hulrEq, hrestEnd⟩ := ih _ _ _ _ hspec
    refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hmem
      · dsimp only
        refine ⟨by omega, by omega, ?_⟩
        by_cases hp0 : (sys.circuits.getD ci default).preprocessedHeight = 0
        · exact Or.inl hp0
        · exact Or.inr (by rw [← hpow]; exact hprepBad hp0)
      · exact hrestAll q hmem
    · simp only [List.map_cons, List.sum_cons, hflbEq, hpow]; omega
    · simp only [List.map_cons, List.sum_cons, hwrEq, hpow]; omega
    · simp only [List.map_cons, List.sum_cons, hurEq, hpow, Nat.mul_one]; omega
    · simp only [List.map_cons, List.sum_cons, hulrEq, hpow]; omega
    · cases rest with
      | nil =>
        cases hspec
        exact ⟨by omega, by omega⟩
      | cons _ _ => exact hrestEnd (by simp)

private theorem forIn_shard_loop_eq (policy : V7RomPolicy) (minLogDegree maxLogDeg : Nat)
    (sys : System Goldilocks Digest64) (h : ShardHeader Goldilocks Digest64)
    (xs : List (Nat × Nat)) (flb wr ur ulr : Nat) :
    (forIn (m := Id) xs (none, flb, wr, ur, ulr) fun (ci, pos) st =>
      let ld := h.logDegrees.getD pos 0
      if ld < minLogDegree || ld > maxLogDeg then pure (ForInStep.done (some false, st.2))
      else
        let c := sys.circuits.getD ci default
        let height := 1 <<< ld
        if c.preprocessedHeight != 0 && c.preprocessedHeight != height then
          pure (ForInStep.done (some false, st.2))
        else
          let w := max 1 (policy.circuitRowWeight c)
          let wr1 := st.2.2.1 + height * w
          if wr1 > MAX_BATCH_ROWS then pure (ForInStep.done (some false, st.2.1, wr1, st.2.2.2.1, st.2.2.2.2))
          else
            let ur1 := st.2.2.2.1 + height
            let ulr1 := st.2.2.2.2 + height * c.graph.lookups.size
            let flb1 := st.2.1 + height * max c.graph.lookups.size 1
            if flb1 ≥ Goldilocks.order then pure (ForInStep.done (some false, flb1, wr1, ur1, ulr1))
            else pure (ForInStep.yield (none, flb1, wr1, ur1, ulr1))).run.1 = none →
    ∃ flb' wr' ur' ulr',
      v7ShardLoopSpec policy minLogDegree maxLogDeg sys h xs (flb, wr, ur, ulr) =
        some (flb', wr', ur', ulr') ∧
      (forIn (m := Id) xs (none, flb, wr, ur, ulr) fun (ci, pos) st =>
        let ld := h.logDegrees.getD pos 0
        if ld < minLogDegree || ld > maxLogDeg then pure (ForInStep.done (some false, st.2))
        else
          let c := sys.circuits.getD ci default
          let height := 1 <<< ld
          if c.preprocessedHeight != 0 && c.preprocessedHeight != height then
            pure (ForInStep.done (some false, st.2))
          else
            let w := max 1 (policy.circuitRowWeight c)
            let wr1 := st.2.2.1 + height * w
            if wr1 > MAX_BATCH_ROWS then pure (ForInStep.done (some false, st.2.1, wr1, st.2.2.2.1, st.2.2.2.2))
            else
              let ur1 := st.2.2.2.1 + height
              let ulr1 := st.2.2.2.2 + height * c.graph.lookups.size
              let flb1 := st.2.1 + height * max c.graph.lookups.size 1
              if flb1 ≥ Goldilocks.order then pure (ForInStep.done (some false, flb1, wr1, ur1, ulr1))
              else pure (ForInStep.yield (none, flb1, wr1, ur1, ulr1))).run =
        (none, flb', wr', ur', ulr') := by
  induction xs generalizing flb wr ur ulr with
  | nil =>
    intro _
    exact ⟨flb, wr, ur, ulr, rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨ci, pos⟩
    intro hnone
    rw [List.forIn_cons] at hnone ⊢
    simp only [Id.run_bind] at hnone ⊢
    unfold v7ShardLoopSpec
    dsimp only at hnone ⊢
    by_cases h1 : (decide (h.logDegrees.getD pos 0 < minLogDegree) ||
        decide (h.logDegrees.getD pos 0 > maxLogDeg)) = true
    · simp only [h1, ↓reduceIte, Id.run_pure] at hnone; cases hnone
    simp only [h1] at hnone ⊢
    by_cases h2 : ((sys.circuits.getD ci default).preprocessedHeight != 0 &&
        (sys.circuits.getD ci default).preprocessedHeight != 1 <<< h.logDegrees.getD pos 0) = true
    · simp only [h2, ↓reduceIte] at hnone; cases hnone
    simp only [h2] at hnone ⊢
    by_cases h3 : wr + 1 <<< h.logDegrees.getD pos 0 *
        max 1 (policy.circuitRowWeight (sys.circuits.getD ci default)) > MAX_BATCH_ROWS
    · simp only [h3, ↓reduceIte] at hnone; cases hnone
    simp only [h3, ↓reduceIte] at hnone ⊢
    by_cases h4 : flb + 1 <<< h.logDegrees.getD pos 0 *
        max (sys.circuits.getD ci default).graph.lookups.size 1 ≥ Goldilocks.order
    · simp only [h4, ↓reduceIte] at hnone; cases hnone
    simp only [h4, ↓reduceIte] at hnone ⊢
    exact ih _ _ _ _ hnone

private theorem list_forIn_congr {α β : Type} (l : List α) (init : β)
    (f g : α → β → Id (ForInStep β)) (hfg : ∀ a b, (f a b).run = (g a b).run) :
    (forIn (m := Id) l init f) = (forIn (m := Id) l init g) := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    have hfx : f x init = g x init := hfg x init
    rw [hfx]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => exact ih b

private theorem totalClaims_le_rectClaims (headers : Array (ShardHeader Goldilocks Digest64)) :
    headers.foldl (fun acc h => acc + h.claims.size) 0 ≤
      headers.size * max 1 (headers.foldl (fun acc h => max acc h.claims.size) 0) := by
  have hmaxMem : ∀ (l : List (ShardHeader Goldilocks Digest64)) (init : Nat)
      (h : ShardHeader Goldilocks Digest64), h ∈ l →
      h.claims.size ≤ l.foldl (fun acc x => max acc x.claims.size) init := by
    intro l
    induction l with
    | nil => intro _ _ hm; cases hm
    | cons a tl ih =>
      intro init h hm
      simp only [List.foldl_cons]
      have hmono : ∀ (xs : List (ShardHeader Goldilocks Digest64)) (b : Nat),
          b ≤ xs.foldl (fun acc x => max acc x.claims.size) b := by
        intro xs
        induction xs with
        | nil => intro b; exact Nat.le_refl b
        | cons y ys ihy =>
          intro b
          simp only [List.foldl_cons]
          exact (Nat.le_max_left b y.claims.size).trans (ihy _)
      rcases List.mem_cons.mp hm with rfl | htl
      · exact (Nat.le_max_right init h.claims.size).trans (hmono tl _)
      · exact ih _ h htl
  have hsum : ∀ (l : List (ShardHeader Goldilocks Digest64)) (M init : Nat),
      (∀ h ∈ l, h.claims.size ≤ M) →
      l.foldl (fun acc h => acc + h.claims.size) init ≤ init + l.length * M := by
    intro l
    induction l with
    | nil => intro _ init _; simp
    | cons a tl ih =>
      intro M init hall
      simp only [List.foldl_cons, List.length_cons]
      have ha : a.claims.size ≤ M := hall a List.mem_cons_self
      have htl := ih M (init + a.claims.size) (fun x hx => hall x (List.mem_cons_of_mem a hx))
      rw [Nat.succ_mul]
      omega
  rw [← Array.foldl_toList]
  have hall : ∀ h ∈ headers.toList,
      h.claims.size ≤ max 1 (headers.foldl (fun acc x => max acc x.claims.size) 0) := by
    intro h hm
    rw [← Array.foldl_toList]
    exact (hmaxMem headers.toList 0 h hm).trans (Nat.le_max_right 1 _)
  have h := hsum headers.toList (max 1 (headers.foldl (fun acc x => max acc x.claims.size) 0)) 0 hall
  simpa using h

set_option maxHeartbeats 800000 in
private theorem v7BatchPreambleOkWith_sound_core {P : Type} {policy : V7RomPolicy} {isZk : Bool}
    {minLogDegree randomizerWidth : Nat} {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (h : v7BatchPreambleOkWith policy isZk minLogDegree randomizerWidth sys pb = true) :
    let pre := pb.batch.preamble
    let headers := pre.headers
    let messages := pre.messages
    let shards := headers.size
    let maxLogDeg := v7MaxLogDegree sys.fri.logBlowup isZk
    let pairs := v7Pairs sys.fri.logBlowup
    let totalClaims := headers.foldl (fun acc h => acc + h.claims.size) 0
    let maxShardClaims := headers.foldl (fun acc h => max acc h.claims.size) 0
    let weightedRows := Admissible.preambleRows (fun c => max 1 (policy.circuitRowWeight c)) sys pre
    let unweightedRows := Admissible.preambleRows (fun _ => 1) sys pre
    let unweightedLookupRows := Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre
    let fieldLookupBudget := totalClaims + messages.size +
      Admissible.preambleRows (fun c => max c.graph.lookups.size 1) sys pre
    let lenKey := max V7_MIN_MESSAGE_LEN (sys.circuits.foldl (fun acc c =>
      c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)
    let maxItems := min (V7_ROUND_BUDGET / (2 * lenKey)) (Goldilocks.order - 1)
    let lookupRowsCap := maxItems - V7_FIXED_ITEMS
    let maxClaimLen := headers.foldl (fun acc h =>
      h.claims.foldl (fun a cl => max a cl.size) acc) 0
    let maxLen := max lenKey maxClaimLen
    let rectItems := headers.size * max 1 maxShardClaims + messages.size + unweightedLookupRows
    1 ≤ shards ∧ shards ≤ V7_MAX_BATCH_SHARDS ∧
    pb.batch.proofs.size = shards ∧
    0 < maxLogDeg ∧ 0 < pairs ∧
    policy.hasForbiddenMemseg sys.circuits = false ∧
    (shards = 1 ∨ policy.hasUnsegmentedRom sys.circuits = false) ∧
    Admissible.fixedActiveOk sys pre = true ∧
    checkClosurePairsV7 (policy.romWidths sys.circuits) shards messages = true ∧
    weightedRows ≤ MAX_BATCH_ROWS ∧
    0 < lookupRowsCap ∧
    unweightedRows ≤ min (V7_ROUND_BUDGET / pairs) MAX_BATCH_ROWS ∧
    unweightedLookupRows ≤ lookupRowsCap ∧
    fieldLookupBudget < Goldilocks.order ∧
    rectItems < Goldilocks.order ∧
    2 * rectItems * maxLen ≤ V7_ROUND_BUDGET ∧
    (∀ hdr ∈ headers,
      hdr.active.size = sys.circuits.size ∧
      !(activeIndices hdr.active).isEmpty ∧
      hdr.logDegrees.size = (activeIndices hdr.active).length ∧
      v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr = true ∧
      ∀ p ∈ (activeIndices hdr.active).zipIdx,
        minLogDegree ≤ hdr.logDegrees.getD p.2 0 ∧
        hdr.logDegrees.getD p.2 0 ≤ maxLogDeg ∧
        ((sys.circuits.getD p.1 default).preprocessedHeight = 0 ∨
         (sys.circuits.getD p.1 default).preprocessedHeight = 2 ^ hdr.logDegrees.getD p.2 0)) := by
  unfold v7BatchPreambleOkWith at h
  have hpeel : ∀ {c : Prop} [Decidable c] {k : Bool}, (if c then false else k) = true → ¬ c ∧ k = true := by
    intro c _ k hk
    by_cases hc : c
    · simp [hc] at hk
    · simp [hc] at hk; exact ⟨hc, hk⟩
  obtain ⟨hshBad, h⟩ := hpeel h
  obtain ⟨hdegBad, h⟩ := hpeel h
  obtain ⟨hforbBad, h⟩ := hpeel h
  obtain ⟨hunsegBad, h⟩ := hpeel h
  obtain ⟨hfixActBad, h⟩ := hpeel h
  obtain ⟨hclosBad, h⟩ := hpeel h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, not_or, not_and, Decidable.not_not] at hshBad hdegBad hforbBad hunsegBad hfixActBad hclosBad
  have hshPos : 1 ≤ pb.batch.preamble.headers.size := by omega
  have hshLe : pb.batch.preamble.headers.size ≤ V7_MAX_BATCH_SHARDS := by omega
  have hprfEq : pb.batch.proofs.size = pb.batch.preamble.headers.size := hshBad.2
  have hmaxPos : 0 < v7MaxLogDegree sys.fri.logBlowup isZk := by omega
  have hpairsPos : 0 < v7Pairs sys.fri.logBlowup := by omega
  have hforbF : policy.hasForbiddenMemseg sys.circuits = false := Bool.eq_false_iff.mpr hforbBad
  have hunseg : pb.batch.preamble.headers.size = 1 ∨ policy.hasUnsegmentedRom sys.circuits = false := by
    by_cases h1 : pb.batch.preamble.headers.size = 1
    · exact Or.inl h1
    · exact Or.inr (Bool.eq_false_iff.mpr (hunsegBad h1))
  have hfixAct : Admissible.fixedActiveOk sys pb.batch.preamble = true := by
    cases hf : Admissible.fixedActiveOk sys pb.batch.preamble
    · simp [hf] at hfixActBad
    · rfl
  have hclos : checkClosurePairsV7 (policy.romWidths sys.circuits) pb.batch.preamble.headers.size
      pb.batch.preamble.messages = true := by
    cases hc : checkClosurePairsV7 (policy.romWidths sys.circuits) pb.batch.preamble.headers.size
        pb.batch.preamble.messages
    · simp [hc] at hclosBad
    · rfl
  -- Unpack the `Id.run do` body
  let totalClaims := pb.batch.preamble.headers.foldl (fun acc hdr => acc + hdr.claims.size) 0
  let maxLogDeg := v7MaxLogDegree sys.fri.logBlowup isZk
  let pairs := v7Pairs sys.fri.logBlowup
  dsimp only [Id.run] at h
  obtain ⟨hflbInit, h⟩ := hpeel h
  let ourInner : ShardHeader Goldilocks Digest64 → (Nat × Nat) →
      Option Bool × Nat × Nat × Nat × Nat → Id (ForInStep (Option Bool × Nat × Nat × Nat × Nat)) :=
    fun hdr (ci, pos) st2 =>
      let ld := hdr.logDegrees.getD pos 0
      if ld < minLogDegree || ld > maxLogDeg then pure (ForInStep.done (some false, st2.2))
      else
        let c := sys.circuits.getD ci default
        let height := 1 <<< ld
        if c.preprocessedHeight != 0 && c.preprocessedHeight != height then
          pure (ForInStep.done (some false, st2.2))
        else
          let w := max 1 (policy.circuitRowWeight c)
          let wr1 := st2.2.2.1 + height * w
          if wr1 > MAX_BATCH_ROWS then pure (ForInStep.done (some false, st2.2.1, wr1, st2.2.2.2.1, st2.2.2.2.2))
          else
            let ur1 := st2.2.2.2.1 + height
            let ulr1 := st2.2.2.2.2 + height * c.graph.lookups.size
            let flb1 := st2.2.1 + height * max c.graph.lookups.size 1
            if flb1 ≥ Goldilocks.order then pure (ForInStep.done (some false, flb1, wr1, ur1, ulr1))
            else pure (ForInStep.yield (none, flb1, wr1, ur1, ulr1))
  let ourOuter : ShardHeader Goldilocks Digest64 →
      Option Bool × Nat × Nat × Nat × Nat → Id (ForInStep (Option Bool × Nat × Nat × Nat × Nat)) :=
    fun hdr st =>
      if hdr.active.size != sys.circuits.size then pure (ForInStep.done (some false, st.2))
      else
        let act := activeIndices hdr.active
        if act.isEmpty || hdr.logDegrees.size != act.length then
          pure (ForInStep.done (some false, st.2))
        else
          let r := (forIn (m := Id) act.zipIdx (none, st.2) (ourInner hdr)).run
          match r.1 with
          | some b => pure (ForInStep.done (some b, r.2))
          | none =>
            if !v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr then
              pure (ForInStep.done (some false, r.2))
            else pure (ForInStep.yield (none, r.2))
  -- Prove the outer `for hdr in headers` loop invariant by induction on `headers.toList`
  have houter : ∀ (hs : List (ShardHeader Goldilocks Digest64)) (flb wr ur ulr : Nat),
      flb < Goldilocks.order → wr ≤ MAX_BATCH_ROWS →
      (forIn (m := Id) hs (none, flb, wr, ur, ulr) ourOuter).run.1 = none →
      ∃ flb' wr' ur' ulr',
        (forIn (m := Id) hs (none, flb, wr, ur, ulr) ourOuter).run = (none, flb', wr', ur', ulr') ∧
        flb' = flb + (hs.map (Admissible.headerRows (fun c => max c.graph.lookups.size 1) sys)).sum ∧
        wr' = wr + (hs.map (Admissible.headerRows (fun c => max 1 (policy.circuitRowWeight c)) sys)).sum ∧
        ur' = ur + (hs.map (Admissible.headerRows (fun _ => 1) sys)).sum ∧
        ulr' = ulr + (hs.map (Admissible.headerRows (fun c => c.graph.lookups.size) sys)).sum ∧
        wr' ≤ MAX_BATCH_ROWS ∧
        flb' < Goldilocks.order ∧
        ∀ hdr ∈ hs,
          hdr.active.size = sys.circuits.size ∧
          !(activeIndices hdr.active).isEmpty ∧
          hdr.logDegrees.size = (activeIndices hdr.active).length ∧
          v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr = true ∧
          ∀ p ∈ (activeIndices hdr.active).zipIdx,
            minLogDegree ≤ hdr.logDegrees.getD p.2 0 ∧
            hdr.logDegrees.getD p.2 0 ≤ maxLogDeg ∧
            ((sys.circuits.getD p.1 default).preprocessedHeight = 0 ∨
             (sys.circuits.getD p.1 default).preprocessedHeight = 2 ^ hdr.logDegrees.getD p.2 0) := by
    intro hs
    induction hs with
    | nil =>
      intro flb wr ur ulr hflb hwr _
      exact ⟨flb, wr, ur, ulr, rfl, by simp, by simp, by simp, by simp, hwr, hflb,
        fun _ hmem => by cases hmem⟩
    | cons hdr rest ih =>
      intro flb wr ur ulr hflb hwr hnone
      rw [List.forIn_cons] at hnone ⊢
      simp only [Id.run_bind, ourOuter] at hnone ⊢
      by_cases hactSz : (hdr.active.size != sys.circuits.size) = true
      · simp only [hactSz, ↓reduceIte, Id.run_pure] at hnone; cases hnone
      · simp only [hactSz] at hnone
        by_cases hactOk : ((activeIndices hdr.active).isEmpty ||
            hdr.logDegrees.size != (activeIndices hdr.active).length) = true
        · simp only [hactOk, ↓reduceIte] at hnone; cases hnone
        · simp only [hactOk] at hnone
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hactSz hactOk
          cases hr1 : (forIn (m := Id) (activeIndices hdr.active).zipIdx (none, flb, wr, ur, ulr) _).run.1 with
          | some b =>
            simp only [hr1] at hnone
            cases hnone
          | none =>
            simp only [hr1] at hnone
            by_cases htensorBad : (!v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr) = true
            · simp only [htensorBad, ↓reduceIte] at hnone; cases hnone
            · simp only [htensorBad] at hnone
              have htensor : v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr = true := by
                cases ht : v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr
                · exact absurd (by simp [ht]) htensorBad
                · rfl
              obtain ⟨flb1, wr1, ur1, ulr1, hspec, hrun1⟩ :=
                forIn_shard_loop_eq policy minLogDegree maxLogDeg sys hdr
                  (activeIndices hdr.active).zipIdx flb wr ur ulr hr1
              rw [hrun1] at hnone
              obtain ⟨hpAll, hflb1, hwr1, hur1, hulr1, hneEnd⟩ :=
                v7ShardLoopSpec_sound policy minLogDegree maxLogDeg sys hdr
                  (activeIndices hdr.active).zipIdx flb wr ur ulr flb1 wr1 ur1 ulr1 hspec
              have hzipNe : (activeIndices hdr.active).zipIdx ≠ [] := by
                intro hnil
                have hlen : (activeIndices hdr.active).zipIdx.length = 0 := by rw [hnil]; rfl
                rw [List.length_zipIdx] at hlen
                have hempty : (activeIndices hdr.active).isEmpty = true := by
                  cases ha : activeIndices hdr.active with
                  | nil => rfl
                  | cons _ _ => simp [ha] at hlen
                exact hactOk.1 hempty
              obtain ⟨hwr1Le, hflb1Lt⟩ := hneEnd hzipNe
              obtain ⟨flb', wr', ur', ulr', hrunRest, hflb', hwr', hur', hulr', hwr'Le, hflb'Lt, hrestAll⟩ :=
                ih flb1 wr1 ur1 ulr1 hflb1Lt hwr1Le hnone
              refine ⟨flb', wr', ur', ulr', ?_, ?_, ?_, ?_, ?_, hwr'Le, hflb'Lt, fun hdr' hmem => ?_⟩
              · have hactSzF : (hdr.active.size != sys.circuits.size) = false := by simp [hactSz]
                have hactOkF : ((activeIndices hdr.active).isEmpty ||
                    hdr.logDegrees.size != (activeIndices hdr.active).length) = false := by
                  have heF : (activeIndices hdr.active).isEmpty = false := Bool.eq_false_iff.mpr hactOk.1
                  simp [heF, hactOk.2]
                have hrun1' : (forIn (m := Id) (activeIndices hdr.active).zipIdx
                    (none, flb, wr, ur, ulr) (ourInner hdr)).run = (none, flb1, wr1, ur1, ulr1) := hrun1
                simp only [hactSzF, hactOkF, htensor, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
                  hrun1', Id.run_pure]
                exact hrunRest
              · simp only [List.map_cons, List.sum_cons, hflb', hflb1, Admissible.headerRows]; omega
              · simp only [List.map_cons, List.sum_cons, hwr', hwr1, Admissible.headerRows]; omega
              · simp only [List.map_cons, List.sum_cons, hur', hur1, Admissible.headerRows]; omega
              · simp only [List.map_cons, List.sum_cons, hulr', hulr1, Admissible.headerRows]; omega
              · rcases List.mem_cons.mp hmem with rfl | htl
                · exact ⟨hactSz, by simp [Bool.eq_false_iff.mpr hactOk.1], hactOk.2, htensor, hpAll⟩
                · exact hrestAll hdr' htl
  -- Connect `Array.forIn` in `h` to `List.forIn` on `headers.toList` and normalize the loop body via `list_forIn_congr`
  rw [← Array.forIn_toList] at h
  rw [list_forIn_congr pb.batch.preamble.headers.toList
      (none, totalClaims + pb.batch.preamble.messages.size, 0, 0, 0) _ ourOuter (by
        intro hdr st
        dsimp only [ourOuter, ourInner]
        by_cases h1 : (hdr.active.size != sys.circuits.size) = true
        · simp only [h1, ↓reduceIte]
        simp only [h1]
        by_cases h2 : ((activeIndices hdr.active).isEmpty ||
            hdr.logDegrees.size != (activeIndices hdr.active).length) = true
        · simp only [h2, ↓reduceIte]
        simp only [h2]
        have hinnerEq :
            (forIn (m := Id) (activeIndices hdr.active).zipIdx
              (none, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2) fun x __s =>
              if (decide (hdr.logDegrees.getD x.2 0 < minLogDegree) ||
                  decide (hdr.logDegrees.getD x.2 0 > maxLogDeg)) = true then
                pure (ForInStep.done (some false, __s.2.1, __s.2.2.1, __s.2.2.2.1, __s.2.2.2.2))
              else
                let c := sys.circuits.getD x.1 default
                let height := 1 <<< hdr.logDegrees.getD x.2 0
                if (c.preprocessedHeight != 0 && c.preprocessedHeight != height) = true then
                  pure (ForInStep.done (some false, __s.2.1, __s.2.2.1, __s.2.2.2.1, __s.2.2.2.2))
                else
                  let wr1 := __s.2.2.1 + height * max 1 (policy.circuitRowWeight c)
                  if wr1 > MAX_BATCH_ROWS then
                    pure (ForInStep.done (some false, __s.2.1, wr1, __s.2.2.2.1, __s.2.2.2.2))
                  else
                    let ur1 := __s.2.2.2.1 + height
                    let ulr1 := __s.2.2.2.2 + height * c.graph.lookups.size
                    let flb1 := __s.2.1 + height * max c.graph.lookups.size 1
                    if flb1 ≥ Goldilocks.order then
                      pure (ForInStep.done (some false, flb1, wr1, ur1, ulr1))
                    else pure (ForInStep.yield (none, flb1, wr1, ur1, ulr1))) =
            forIn (m := Id) (activeIndices hdr.active).zipIdx (none, st.2) (ourInner hdr) :=
          list_forIn_congr _ _ _ _ (fun ⟨ci, pos⟩ st2 => rfl)
        rw [hinnerEq]
        simp only [Bool.false_eq_true, ↓reduceIte, Id.run_bind]
        cases (forIn (m := Id) (activeIndices hdr.active).zipIdx (none, st.2) (ourInner hdr)).run.1 <;> rfl)] at h
  dsimp only [Bind.bind, Pure.pure, Id.run] at h
  cases hloopRes : (forIn (m := Id) pb.batch.preamble.headers.toList
      (none, totalClaims + pb.batch.preamble.messages.size, 0, 0, 0) ourOuter).run.1 with
  | some b =>
    have hfalseOnly : ∀ (hs : List (ShardHeader Goldilocks Digest64)) (flb wr ur ulr : Nat) (b : Bool),
        (forIn (m := Id) hs (none, flb, wr, ur, ulr) ourOuter).run.1 = some b → b = false := by
      intro hs
      induction hs with
      | nil => intro _ _ _ _ _ h1; cases h1
      | cons hdr rest ih =>
        intro flb wr ur ulr b h1
        rw [List.forIn_cons] at h1
        simp only [Id.run_bind, ourOuter] at h1
        by_cases hc1 : (hdr.active.size != sys.circuits.size) = true
        · simp only [hc1, ↓reduceIte, Id.run_pure] at h1; exact (Option.some.inj h1).symm
        simp only [hc1] at h1
        by_cases hc2 : ((activeIndices hdr.active).isEmpty ||
            hdr.logDegrees.size != (activeIndices hdr.active).length) = true
        · simp only [hc2, ↓reduceIte] at h1; exact (Option.some.inj h1).symm
        simp only [hc2] at h1
        have hinnerF : ∀ (xs : List (Nat × Nat)) (a1 a2 a3 a4 : Nat) (b0 : Bool),
            (forIn (m := Id) xs (none, a1, a2, a3, a4) (ourInner hdr)).run.1 = some b0 → b0 = false := by
          intro xs
          induction xs with
          | nil => intro _ _ _ _ _ h2; cases h2
          | cons p tl ih2 =>
            rcases p with ⟨ci, pos⟩
            intro a1 a2 a3 a4 b0 h2
            rw [List.forIn_cons] at h2
            simp only [Id.run_bind, ourInner] at h2
            by_cases hi1 : (decide (hdr.logDegrees.getD pos 0 < minLogDegree) ||
                decide (hdr.logDegrees.getD pos 0 > maxLogDeg)) = true
            · simp only [hi1, ↓reduceIte, Id.run_pure] at h2; exact (Option.some.inj h2).symm
            simp only [hi1] at h2
            by_cases hi2 : ((sys.circuits.getD ci default).preprocessedHeight != 0 &&
                (sys.circuits.getD ci default).preprocessedHeight != 1 <<< hdr.logDegrees.getD pos 0) = true
            · simp only [hi2, ↓reduceIte] at h2; exact (Option.some.inj h2).symm
            simp only [hi2] at h2
            by_cases hi3 : a2 + (1 <<< hdr.logDegrees.getD pos 0) *
                max 1 (policy.circuitRowWeight (sys.circuits.getD ci default)) > MAX_BATCH_ROWS
            · simp only [hi3, ↓reduceIte] at h2; exact (Option.some.inj h2).symm
            simp only [hi3, ↓reduceIte] at h2
            by_cases hi4 : a1 + (1 <<< hdr.logDegrees.getD pos 0) *
                max (sys.circuits.getD ci default).graph.lookups.size 1 ≥ Goldilocks.order
            · simp only [hi4, ↓reduceIte] at h2; exact (Option.some.inj h2).symm
            simp only [hi4, ↓reduceIte] at h2
            exact ih2 _ _ _ _ b0 h2
        cases hr0 : (forIn (m := Id) (activeIndices hdr.active).zipIdx (none, flb, wr, ur, ulr) (ourInner hdr)).run.1 with
        | some b0 =>
          simp only [hr0] at h1
          have hb0 := hinnerF _ _ _ _ _ b0 hr0
          rw [← Option.some.inj h1, hb0]
        | none =>
          simp only [hr0] at h1
          by_cases hc3 : (!v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr) = true
          · simp only [hc3, ↓reduceIte] at h1; exact (Option.some.inj h1).symm
          simp only [hc3] at h1
          exact ih _ _ _ _ b h1
    have hbf : b = false := hfalseOnly _ _ _ _ _ b hloopRes
    subst hbf
    dsimp only [Id.run] at hloopRes
    rw [hloopRes] at h
    cases h
  | none =>
    obtain ⟨flb', wr', ur', ulr', hrunAll, hflb', hwr', hur', hulr', hwr'Le, hflb'Lt, hhdrAll⟩ :=
      houter pb.batch.preamble.headers.toList (totalClaims + pb.batch.preamble.messages.size) 0 0 0
        (by omega) (Nat.zero_le _) hloopRes
    dsimp only [Id.run] at hrunAll
    rw [hrunAll] at h
    dsimp only at h
    obtain ⟨hcapsBad, h⟩ := hpeel h
    obtain ⟨hactOrd, h⟩ := hpeel h
    obtain ⟨hactBud, _⟩ := hpeel h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hcapsBad
    rw [Nat.zero_add] at hwr' hur' hulr'
    have hpreW : Admissible.preambleRows (fun c => max 1 (policy.circuitRowWeight c)) sys pb.batch.preamble = wr' :=
      hwr'.symm
    have hpreU : Admissible.preambleRows (fun _ => 1) sys pb.batch.preamble = ur' := hur'.symm
    have hpreL : Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble = ulr' := hulr'.symm
    have hpreF : totalClaims + pb.batch.preamble.messages.size +
        Admissible.preambleRows (fun c => max c.graph.lookups.size 1) sys pb.batch.preamble = flb' := hflb'.symm
    refine ⟨hshPos, hshLe, hprfEq, hmaxPos, hpairsPos, hforbF, hunseg, hfixAct, hclos,
      by rw [hpreW]; exact hwr'Le,
      Nat.pos_of_ne_zero hcapsBad.1.1,
      by rw [hpreU]; exact Nat.le_of_not_lt hcapsBad.1.2,
      by rw [hpreL]; exact Nat.le_of_not_lt hcapsBad.2,
      by rw [hpreF]; exact hflb'Lt,
      by rw [hpreL]; exact Nat.lt_of_not_ge hactOrd,
      by rw [hpreL]; exact Nat.le_of_not_lt hactBud,
      fun hdr hmem => hhdrAll hdr (Array.mem_toList_iff.mpr hmem)⟩

/-- Unpack EVERY runtime guard checked by `v7BatchPreambleOkWith` (`1 ≤ shards ≤ 4096`,
`Admissible.fixedActiveOk`, `checkClosurePairsV7`, weighted `MAX_BATCH_ROWS`, `V7_ROUND_BUDGET`
row / lookup-row / item-len budgets, LogUp `< Goldilocks.order`, and per-shard
`v7ShardLinearTensorCapOk`). -/
theorem v7BatchPreambleOkWith_sound {P : Type} {policy : V7RomPolicy} {isZk : Bool}
    {minLogDegree randomizerWidth : Nat} {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (h : v7BatchPreambleOkWith policy isZk minLogDegree randomizerWidth sys pb = true) :
    let pre := pb.batch.preamble
    let headers := pre.headers
    let messages := pre.messages
    let shards := headers.size
    let maxLogDeg := v7MaxLogDegree sys.fri.logBlowup isZk
    let pairs := v7Pairs sys.fri.logBlowup
    let totalClaims := headers.foldl (fun acc h => acc + h.claims.size) 0
    let weightedRows := Admissible.preambleRows (fun c => max 1 (policy.circuitRowWeight c)) sys pre
    let unweightedRows := Admissible.preambleRows (fun _ => 1) sys pre
    let unweightedLookupRows := Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre
    let fieldLookupBudget := totalClaims + messages.size +
      Admissible.preambleRows (fun c => max c.graph.lookups.size 1) sys pre
    let lenKey := max V7_MIN_MESSAGE_LEN (sys.circuits.foldl (fun acc c =>
      c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)
    let maxItems := min (V7_ROUND_BUDGET / (2 * lenKey)) (Goldilocks.order - 1)
    let lookupRowsCap := maxItems - V7_FIXED_ITEMS
    let maxClaimLen := headers.foldl (fun acc h =>
      h.claims.foldl (fun a cl => max a cl.size) acc) 0
    let maxLen := max lenKey maxClaimLen
    let actualItems := totalClaims + messages.size + unweightedLookupRows
    1 ≤ shards ∧ shards ≤ V7_MAX_BATCH_SHARDS ∧
    pb.batch.proofs.size = shards ∧
    0 < maxLogDeg ∧ 0 < pairs ∧
    policy.hasForbiddenMemseg sys.circuits = false ∧
    (shards = 1 ∨ policy.hasUnsegmentedRom sys.circuits = false) ∧
    Admissible.fixedActiveOk sys pre = true ∧
    checkClosurePairsV7 (policy.romWidths sys.circuits) shards messages = true ∧
    weightedRows ≤ MAX_BATCH_ROWS ∧
    0 < lookupRowsCap ∧
    unweightedRows ≤ min (V7_ROUND_BUDGET / pairs) MAX_BATCH_ROWS ∧
    unweightedLookupRows ≤ lookupRowsCap ∧
    fieldLookupBudget < Goldilocks.order ∧
    actualItems < Goldilocks.order ∧
    2 * actualItems * maxLen ≤ V7_ROUND_BUDGET ∧
    (∀ hdr ∈ headers,
      hdr.active.size = sys.circuits.size ∧
      !(activeIndices hdr.active).isEmpty ∧
      hdr.logDegrees.size = (activeIndices hdr.active).length ∧
      v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr = true ∧
      ∀ p ∈ (activeIndices hdr.active).zipIdx,
        minLogDegree ≤ hdr.logDegrees.getD p.2 0 ∧
        hdr.logDegrees.getD p.2 0 ≤ maxLogDeg ∧
        ((sys.circuits.getD p.1 default).preprocessedHeight = 0 ∨
         (sys.circuits.getD p.1 default).preprocessedHeight = 2 ^ hdr.logDegrees.getD p.2 0)) := by
  have hc := v7BatchPreambleOkWith_sound_core h
  have hclLe := totalClaims_le_rectClaims pb.batch.preamble.headers
  have hactLe : pb.batch.preamble.headers.foldl (fun acc h => acc + h.claims.size) 0 +
      pb.batch.preamble.messages.size +
      Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble ≤
      pb.batch.preamble.headers.size *
        max 1 (pb.batch.preamble.headers.foldl (fun acc h => max acc h.claims.size) 0) +
      pb.batch.preamble.messages.size +
      Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble := by omega
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    lt_of_le_of_lt hactLe hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hactLe)).trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## Batch Bounds, Closure Pairs & Rectangular Budget -/

/-- Maximum number of public claims in any single shard header of `pre`. -/
def v7PreambleMaxShardClaims (pre : BatchPreamble Goldilocks Digest64) : Nat :=
  pre.headers.foldl (fun acc h => max acc h.claims.size) 0

/-- Maximum length (in Goldilocks base-field elements) of any public claim in `pre`. -/
def v7PreambleMaxClaimLen (pre : BatchPreamble Goldilocks Digest64) : Nat :=
  pre.headers.foldl (fun acc h =>
    h.claims.foldl (fun a cl => max a cl.size) acc) 0

/-- Per-batch `Bounds` derived directly from a verified transparent `v7` key `sys` and the
actual decoded batch preamble `pre` (`pb.batch.preamble`):
- `shards := pre.headers.size`,
- `claims := max 1 (v7PreambleMaxShardClaims pre)` (covers multi-claim shards `h.claims.size > 1`),
- `messages := pre.messages.size`,
- `len := max V7_MIN_MESSAGE_LEN (max maxLk (v7PreambleMaxClaimLen pre))` (covers long claims
  `c.size > max V7_MIN_MESSAGE_LEN maxLk`),
- `rows := Admissible.preambleRows (fun _ => 1) sys pre`,
- `lookupRows := Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre`.

Unconditionally covers EVERY batch preamble admitted by `v7BatchPreambleOkWith`
(`v7BatchPreambleOkWith_within_v7BatchBounds`). -/
def v7BatchBounds (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) : Bounds :=
  let maxLk := sys.circuits.foldl (fun acc c =>
    c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0
  let lenB := max V7_MIN_MESSAGE_LEN (max maxLk (v7PreambleMaxClaimLen pre))
  { shards := pre.headers.size
    claims := max 1 (v7PreambleMaxShardClaims pre)
    messages := pre.messages.size
    len := lenB
    rows := Admissible.preambleRows (fun _ => 1) sys pre
    lookupRows := Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre }

/-- `Array.foldl max init` is monotone and dominates `List.foldr max 0`. -/
theorem list_foldl_max_eq_foldr_max {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => max acc (f x)) init = max init ((l.map f).foldr max 0) := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.foldr_cons, ih]
    omega

theorem array_foldl_max_eq {α : Type} (f : α → Nat) (arr : Array α) :
    arr.foldl (fun acc x => max acc (f x)) 0 = (arr.toList.map f).foldr max 0 := by
  rw [← Array.foldl_toList, list_foldl_max_eq_foldr_max]
  simp

theorem array_foldl_max_ge_elem (arr : Array Nat) (i : Nat) (hi : i < arr.size) :
    arr[i]'hi ≤ arr.foldl max 0 := by
  have h1 : arr.foldl max 0 = (arr.toList.map id).foldr max 0 := array_foldl_max_eq id arr
  rw [h1]
  have hmem : arr[i]'hi ∈ arr.toList := Array.getElem_mem_toList hi
  clear h1
  generalize arr.toList = l at hmem ⊢
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    simp only [List.map_cons, id_eq, List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact (ih htl).trans (Nat.le_max_right _ _)

theorem array_foldl_max_ge_getD (arr : Array Nat) (i : Nat) :
    arr.getD i 0 ≤ arr.foldl max 0 := by
  by_cases hi : i < arr.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact array_foldl_max_ge_elem arr i hi
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    exact Nat.zero_le _

private theorem array_foldl_max_ge_mem {α : Type} (f : α → Nat) (arr : Array α)
    {x : α} (hx : x ∈ arr) :
    f x ≤ arr.foldl (fun acc a => max acc (f a)) 0 := by
  rw [array_foldl_max_eq]
  have hmem : x ∈ arr.toList := Array.mem_toList_iff.mpr hx
  clear hx
  generalize arr.toList = l at hmem ⊢
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact (ih htl).trans (Nat.le_max_right _ _)

private theorem array_foldl_nested_max_ge_mem {α β : Type} (g : α → Array β) (f : β → Nat)
    (arr : Array α) {x : α} (hx : x ∈ arr) {y : β} (hy : y ∈ g x) :
    f y ≤ arr.foldl (fun acc a => (g a).foldl (fun b c => max b (f c)) acc) 0 := by
  have hnest : ∀ (l : List α) (init : Nat),
      l.foldl (fun acc a => (g a).foldl (fun b c => max b (f c)) acc) init =
      max init ((l.map fun a => ((g a).toList.map f).foldr max 0).foldr max 0) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.foldr_cons, ih]
      rw [← Array.foldl_toList, list_foldl_max_eq_foldr_max]
      omega
  rw [← Array.foldl_toList, hnest, Nat.zero_max]
  have hx' : x ∈ arr.toList := Array.mem_toList_iff.mpr hx
  have hy' : y ∈ (g x).toList := Array.mem_toList_iff.mpr hy
  have hinner : f y ≤ ((g x).toList.map f).foldr max 0 := by
    clear hx hx' hy hnest
    generalize (g x).toList = ys at hy' ⊢
    induction ys with
    | nil => cases hy'
    | cons b tl ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hy' with rfl | htl
      · exact Nat.le_max_left _ _
      · exact (ih htl).trans (Nat.le_max_right _ _)
  have houter : ((g x).toList.map f).foldr max 0 ≤
      (arr.toList.map fun a => ((g a).toList.map f).foldr max 0).foldr max 0 := by
    clear hx hy hy' hinner hnest
    generalize arr.toList = xs at hx' ⊢
    induction xs with
    | nil => cases hx'
    | cons a tl ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hx' with rfl | htl
      · exact Nat.le_max_left _ _
      · exact (ih htl).trans (Nat.le_max_right _ _)
  exact hinner.trans houter

/-- Unpack `checkClosurePairsV7 romWidths shards messages = true`: even message count,
`messages.size ≤ 2 * MAX_CLOSURE_PAIRS`, and every closure message has exact length `3`
(`= V7_MIN_MESSAGE_LEN`). -/
theorem checkClosurePairsV7_sound {romWidths : Array Nat} {shards : Nat}
    {messages : Array (BatchMessage Goldilocks)}
    (h : checkClosurePairsV7 romWidths shards messages = true) :
    messages.size % 2 = 0 ∧
    messages.size ≤ 2 * MAX_CLOSURE_PAIRS ∧
    ∀ m ∈ messages, m.args.size = 3 := by
  unfold checkClosurePairsV7 at h
  by_cases hmod : (messages.size % 2 != 0) = true
  · simp [hmod] at h
  simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
  have heven : messages.size % 2 = 0 := by
    simp only [bne_iff_ne, Decidable.not_not] at hmod
    exact hmod
  by_cases hcap : messages.size / 2 > min MAX_CLOSURE_PAIRS (shards * romWidths.size)
  · simp [hcap] at h
  simp only [hcap, ↓reduceIte] at h
  have hmax : messages.size ≤ 2 * MAX_CLOSURE_PAIRS := by omega
  have hloop : ∀ {f : Nat → Option Bool × Nat × Nat × Bool → Id (ForInStep (Option Bool × Nat × Nat × Bool))}
      {xs : List Nat} {st : Option Bool × Nat × Nat × Bool},
      (forIn (m := Id) xs st f).run.1 ≠ some false →
      st.1 = none →
      (∀ i st st', (f i st).run = ForInStep.done st' → st'.1 = some false) →
      (∀ i st st', (f i st).run = ForInStep.yield st' →
        st'.1 = none ∧
        ∃ pull push, messages[2 * i]? = some pull ∧ messages[2 * i + 1]? = some push ∧
          pull.args.size = 3 ∧ push.args.size = 3) →
      ∀ j ∈ xs,
        ∃ pull push, messages[2 * j]? = some pull ∧ messages[2 * j + 1]? = some push ∧
          pull.args.size = 3 ∧ push.args.size = 3 := by
    intro f xs
    induction xs with
    | nil => intro _ _ _ _ _ j hj; cases hj
    | cons i tl ih =>
      intro st hok hstNone hfDone hfYield j hj
      rw [List.forIn_cons] at hok
      simp only [Id.run_bind] at hok
      cases hbi : (f i st).run with
      | done st' =>
        have hf := hfDone i st st' hbi
        simp only [hbi, Id.run_pure, hf] at hok
        exact absurd rfl hok
      | yield st' =>
        simp only [hbi] at hok
        obtain ⟨hst'None, hpair⟩ := hfYield i st st' hbi
        rcases List.mem_cons.mp hj with rfl | htl
        · exact hpair
        · exact ih hok hst'None hfDone hfYield j htl
  rw [Id.run_bind, Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have hallPairs : ∀ j ∈ List.range' ([:messages.size / 2] : Std.Legacy.Range).start
      ([:messages.size / 2] : Std.Legacy.Range).size ([:messages.size / 2] : Std.Legacy.Range).step,
      ∃ pull push, messages[2 * j]? = some pull ∧ messages[2 * j + 1]? = some push ∧
        pull.args.size = 3 ∧ push.args.size = 3 := by
    have hdone : ∀ (f : Nat → Option Bool × Nat × Nat × Bool → Id (ForInStep (Option Bool × Nat × Nat × Bool)))
        (xs : List Nat) (st : Option Bool × Nat × Nat × Bool),
        (forIn (m := Id) xs st f).run.1 ≠ some false →
        st.1 = none →
        (∀ i st st', (f i st).run = ForInStep.done st' → st'.1 = some false) →
        (∀ i st st', (f i st).run = ForInStep.yield st' →
          st'.1 = none ∧
          ∃ pull push, messages[2 * i]? = some pull ∧ messages[2 * i + 1]? = some push ∧
            pull.args.size = 3 ∧ push.args.size = 3) →
        ∀ j ∈ xs,
          ∃ pull push, messages[2 * j]? = some pull ∧ messages[2 * j + 1]? = some push ∧
            pull.args.size = 3 ∧ push.args.size = 3 :=
      fun _ _ _ h1 h2 h3 h4 => hloop h1 h2 h3 h4
    clear hloop
    split at h
    · rename_i r heq
      simp only [Id.run_pure] at h
      subst h
      have hne' := ne_of_eq_of_ne heq (by decide : some true ≠ some false)
      clear heq
      refine hdone _ _ _ hne' rfl ?_ ?_
      · clear hne' hdone
        intro i st st' hrun
        cases hp1 : messages[2 * i]? with
        | none => rw [hp1] at hrun; cases hrun; rfl
        | some pull =>
          rw [hp1] at hrun; dsimp only at hrun
          cases hp2 : messages[2 * i + 1]? with
          | none => rw [hp2] at hrun; cases hrun; rfl
          | some push =>
            rw [hp2] at hrun; dsimp only at hrun
            by_cases hc1 : (pull.multiplicity.add Goldilocks.one != Goldilocks.zero) = true
            · rw [ite_eq_left hc1] at hrun; cases hrun; rfl
            rw [ite_eq_right hc1] at hrun
            by_cases hc2 : (push.multiplicity != Goldilocks.one) = true
            · rw [ite_eq_left hc2] at hrun; cases hrun; rfl
            rw [ite_eq_right hc2] at hrun
            by_cases hc3 : (pull.args.size != 3 || push.args.size != 3) = true
            · rw [ite_eq_left hc3] at hrun; cases hrun; rfl
            rw [ite_eq_right hc3] at hrun
            cases ha0 : pull.args[0]? with
            | none => rw [ha0] at hrun; cases hrun; rfl
            | some pullCh =>
              rw [ha0] at hrun; dsimp only at hrun
              cases hb0 : push.args[0]? with
              | none => rw [hb0] at hrun; cases hrun; rfl
              | some pushCh =>
                rw [hb0] at hrun; dsimp only at hrun
                by_cases hc4 : (pullCh.val.toNat != MEMSEG_CHANNEL || pushCh.val.toNat != MEMSEG_CHANNEL) = true
                · rw [ite_eq_left hc4] at hrun; cases hrun; rfl
                rw [ite_eq_right hc4] at hrun
                cases ha1 : pull.args[1]? with
                | none => rw [ha1] at hrun; cases hrun; rfl
                | some pullW =>
                  rw [ha1] at hrun; dsimp only at hrun
                  cases hb1 : push.args[1]? with
                  | none => rw [hb1] at hrun; cases hrun; rfl
                  | some pushW =>
                    rw [hb1] at hrun; dsimp only at hrun
                    by_cases hc5 : (pushW.val.toNat != pullW.val.toNat || !romWidths.contains pullW.val.toNat) = true
                    · rw [ite_eq_left hc5] at hrun; cases hrun; rfl
                    rw [ite_eq_right hc5] at hrun
                    cases ha2 : pull.args[2]? with
                    | none => rw [ha2] at hrun; cases hrun; rfl
                    | some pullA =>
                      rw [ha2] at hrun; dsimp only at hrun
                      cases hb2 : push.args[2]? with
                      | none => rw [hb2] at hrun; cases hrun; rfl
                      | some pushB =>
                        rw [hb2] at hrun; dsimp only at hrun
                        by_cases hc6 : pullA.val.toNat ≥ pushB.val.toNat
                        · rw [ite_eq_left hc6] at hrun; cases hrun; rfl
                        rw [ite_eq_right hc6] at hrun
                        by_cases hc7 : st.2.2.2 = true
                        · rw [ite_eq_left hc7] at hrun
                          by_cases hc8 : pullW.val.toNat < st.2.1
                          · rw [ite_eq_left hc8] at hrun; cases hrun; rfl
                          rw [ite_eq_right hc8] at hrun
                          by_cases hc9 : (pullW.val.toNat == st.2.1 && decide (pullA.val.toNat < st.2.2.1)) = true
                          · rw [ite_eq_left hc9] at hrun; cases hrun; rfl
                          rw [ite_eq_right hc9] at hrun; cases hrun
                        · rw [ite_eq_right hc7] at hrun; cases hrun
      · clear hne' hdone
        intro i st st' hrun
        cases hp1 : messages[2 * i]? with
        | none => rw [hp1] at hrun; cases hrun
        | some pull =>
          rw [hp1] at hrun; dsimp only at hrun
          cases hp2 : messages[2 * i + 1]? with
          | none => rw [hp2] at hrun; cases hrun
          | some push =>
            rw [hp2] at hrun; dsimp only at hrun
            by_cases hc1 : (pull.multiplicity.add Goldilocks.one != Goldilocks.zero) = true
            · rw [ite_eq_left hc1] at hrun; cases hrun
            rw [ite_eq_right hc1] at hrun
            by_cases hc2 : (push.multiplicity != Goldilocks.one) = true
            · rw [ite_eq_left hc2] at hrun; cases hrun
            rw [ite_eq_right hc2] at hrun
            by_cases hc3 : (pull.args.size != 3 || push.args.size != 3) = true
            · rw [ite_eq_left hc3] at hrun; cases hrun
            rw [ite_eq_right hc3] at hrun
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hc3
            have hst1 : st'.1 = none := by
              cases ha0 : pull.args[0]? with
              | none => rw [ha0] at hrun; cases hrun
              | some pullCh =>
                rw [ha0] at hrun; dsimp only at hrun
                cases hb0 : push.args[0]? with
                | none => rw [hb0] at hrun; cases hrun
                | some pushCh =>
                  rw [hb0] at hrun; dsimp only at hrun
                  by_cases hc4 : (pullCh.val.toNat != MEMSEG_CHANNEL || pushCh.val.toNat != MEMSEG_CHANNEL) = true
                  · rw [ite_eq_left hc4] at hrun; cases hrun
                  rw [ite_eq_right hc4] at hrun
                  cases ha1 : pull.args[1]? with
                  | none => rw [ha1] at hrun; cases hrun
                  | some pullW =>
                    rw [ha1] at hrun; dsimp only at hrun
                    cases hb1 : push.args[1]? with
                    | none => rw [hb1] at hrun; cases hrun
                    | some pushW =>
                      rw [hb1] at hrun; dsimp only at hrun
                      by_cases hc5 : (pushW.val.toNat != pullW.val.toNat || !romWidths.contains pullW.val.toNat) = true
                      · rw [ite_eq_left hc5] at hrun; cases hrun
                      rw [ite_eq_right hc5] at hrun
                      cases ha2 : pull.args[2]? with
                      | none => rw [ha2] at hrun; cases hrun
                      | some pullA =>
                        rw [ha2] at hrun; dsimp only at hrun
                        cases hb2 : push.args[2]? with
                        | none => rw [hb2] at hrun; cases hrun
                        | some pushB =>
                          rw [hb2] at hrun; dsimp only at hrun
                          by_cases hc6 : pullA.val.toNat ≥ pushB.val.toNat
                          · rw [ite_eq_left hc6] at hrun; cases hrun
                          rw [ite_eq_right hc6] at hrun
                          by_cases hc7 : st.2.2.2 = true
                          · rw [ite_eq_left hc7] at hrun
                            by_cases hc8 : pullW.val.toNat < st.2.1
                            · rw [ite_eq_left hc8] at hrun; cases hrun
                            rw [ite_eq_right hc8] at hrun
                            by_cases hc9 : (pullW.val.toNat == st.2.1 && decide (pullA.val.toNat < st.2.2.1)) = true
                            · rw [ite_eq_left hc9] at hrun; cases hrun
                            rw [ite_eq_right hc9] at hrun; cases hrun; rfl
                          · rw [ite_eq_right hc7] at hrun; cases hrun; rfl
            exact ⟨hst1, pull, push, rfl, rfl, hc3.1, hc3.2⟩
    · rename_i heq
      have hne' := ne_of_eq_of_ne heq (by decide : none ≠ some false)
      clear h heq
      refine hdone _ _ _ hne' rfl ?_ ?_
      · clear hne' hdone
        intro i st st' hrun
        cases hp1 : messages[2 * i]? with
        | none => rw [hp1] at hrun; cases hrun; rfl
        | some pull =>
          rw [hp1] at hrun; dsimp only at hrun
          cases hp2 : messages[2 * i + 1]? with
          | none => rw [hp2] at hrun; cases hrun; rfl
          | some push =>
            rw [hp2] at hrun; dsimp only at hrun
            by_cases hc1 : (pull.multiplicity.add Goldilocks.one != Goldilocks.zero) = true
            · rw [ite_eq_left hc1] at hrun; cases hrun; rfl
            rw [ite_eq_right hc1] at hrun
            by_cases hc2 : (push.multiplicity != Goldilocks.one) = true
            · rw [ite_eq_left hc2] at hrun; cases hrun; rfl
            rw [ite_eq_right hc2] at hrun
            by_cases hc3 : (pull.args.size != 3 || push.args.size != 3) = true
            · rw [ite_eq_left hc3] at hrun; cases hrun; rfl
            rw [ite_eq_right hc3] at hrun
            cases ha0 : pull.args[0]? with
            | none => rw [ha0] at hrun; cases hrun; rfl
            | some pullCh =>
              rw [ha0] at hrun; dsimp only at hrun
              cases hb0 : push.args[0]? with
              | none => rw [hb0] at hrun; cases hrun; rfl
              | some pushCh =>
                rw [hb0] at hrun; dsimp only at hrun
                by_cases hc4 : (pullCh.val.toNat != MEMSEG_CHANNEL || pushCh.val.toNat != MEMSEG_CHANNEL) = true
                · rw [ite_eq_left hc4] at hrun; cases hrun; rfl
                rw [ite_eq_right hc4] at hrun
                cases ha1 : pull.args[1]? with
                | none => rw [ha1] at hrun; cases hrun; rfl
                | some pullW =>
                  rw [ha1] at hrun; dsimp only at hrun
                  cases hb1 : push.args[1]? with
                  | none => rw [hb1] at hrun; cases hrun; rfl
                  | some pushW =>
                    rw [hb1] at hrun; dsimp only at hrun
                    by_cases hc5 : (pushW.val.toNat != pullW.val.toNat || !romWidths.contains pullW.val.toNat) = true
                    · rw [ite_eq_left hc5] at hrun; cases hrun; rfl
                    rw [ite_eq_right hc5] at hrun
                    cases ha2 : pull.args[2]? with
                    | none => rw [ha2] at hrun; cases hrun; rfl
                    | some pullA =>
                      rw [ha2] at hrun; dsimp only at hrun
                      cases hb2 : push.args[2]? with
                      | none => rw [hb2] at hrun; cases hrun; rfl
                      | some pushB =>
                        rw [hb2] at hrun; dsimp only at hrun
                        by_cases hc6 : pullA.val.toNat ≥ pushB.val.toNat
                        · rw [ite_eq_left hc6] at hrun; cases hrun; rfl
                        rw [ite_eq_right hc6] at hrun
                        by_cases hc7 : st.2.2.2 = true
                        · rw [ite_eq_left hc7] at hrun
                          by_cases hc8 : pullW.val.toNat < st.2.1
                          · rw [ite_eq_left hc8] at hrun; cases hrun; rfl
                          rw [ite_eq_right hc8] at hrun
                          by_cases hc9 : (pullW.val.toNat == st.2.1 && decide (pullA.val.toNat < st.2.2.1)) = true
                          · rw [ite_eq_left hc9] at hrun; cases hrun; rfl
                          rw [ite_eq_right hc9] at hrun; cases hrun
                        · rw [ite_eq_right hc7] at hrun; cases hrun
      · clear hne' hdone
        intro i st st' hrun
        cases hp1 : messages[2 * i]? with
        | none => rw [hp1] at hrun; cases hrun
        | some pull =>
          rw [hp1] at hrun; dsimp only at hrun
          cases hp2 : messages[2 * i + 1]? with
          | none => rw [hp2] at hrun; cases hrun
          | some push =>
            rw [hp2] at hrun; dsimp only at hrun
            by_cases hc1 : (pull.multiplicity.add Goldilocks.one != Goldilocks.zero) = true
            · rw [ite_eq_left hc1] at hrun; cases hrun
            rw [ite_eq_right hc1] at hrun
            by_cases hc2 : (push.multiplicity != Goldilocks.one) = true
            · rw [ite_eq_left hc2] at hrun; cases hrun
            rw [ite_eq_right hc2] at hrun
            by_cases hc3 : (pull.args.size != 3 || push.args.size != 3) = true
            · rw [ite_eq_left hc3] at hrun; cases hrun
            rw [ite_eq_right hc3] at hrun
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hc3
            have hst1 : st'.1 = none := by
              cases ha0 : pull.args[0]? with
              | none => rw [ha0] at hrun; cases hrun
              | some pullCh =>
                rw [ha0] at hrun; dsimp only at hrun
                cases hb0 : push.args[0]? with
                | none => rw [hb0] at hrun; cases hrun
                | some pushCh =>
                  rw [hb0] at hrun; dsimp only at hrun
                  by_cases hc4 : (pullCh.val.toNat != MEMSEG_CHANNEL || pushCh.val.toNat != MEMSEG_CHANNEL) = true
                  · rw [ite_eq_left hc4] at hrun; cases hrun
                  rw [ite_eq_right hc4] at hrun
                  cases ha1 : pull.args[1]? with
                  | none => rw [ha1] at hrun; cases hrun
                  | some pullW =>
                    rw [ha1] at hrun; dsimp only at hrun
                    cases hb1 : push.args[1]? with
                    | none => rw [hb1] at hrun; cases hrun
                    | some pushW =>
                      rw [hb1] at hrun; dsimp only at hrun
                      by_cases hc5 : (pushW.val.toNat != pullW.val.toNat || !romWidths.contains pullW.val.toNat) = true
                      · rw [ite_eq_left hc5] at hrun; cases hrun
                      rw [ite_eq_right hc5] at hrun
                      cases ha2 : pull.args[2]? with
                      | none => rw [ha2] at hrun; cases hrun
                      | some pullA =>
                        rw [ha2] at hrun; dsimp only at hrun
                        cases hb2 : push.args[2]? with
                        | none => rw [hb2] at hrun; cases hrun
                        | some pushB =>
                          rw [hb2] at hrun; dsimp only at hrun
                          by_cases hc6 : pullA.val.toNat ≥ pushB.val.toNat
                          · rw [ite_eq_left hc6] at hrun; cases hrun
                          rw [ite_eq_right hc6] at hrun
                          by_cases hc7 : st.2.2.2 = true
                          · rw [ite_eq_left hc7] at hrun
                            by_cases hc8 : pullW.val.toNat < st.2.1
                            · rw [ite_eq_left hc8] at hrun; cases hrun
                            rw [ite_eq_right hc8] at hrun
                            by_cases hc9 : (pullW.val.toNat == st.2.1 && decide (pullA.val.toNat < st.2.2.1)) = true
                            · rw [ite_eq_left hc9] at hrun; cases hrun
                            rw [ite_eq_right hc9] at hrun; cases hrun; rfl
                          · rw [ite_eq_right hc7] at hrun; cases hrun; rfl
            exact ⟨hst1, pull, push, rfl, rfl, hc3.1, hc3.2⟩
  refine ⟨heven, hmax, fun m hm => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := Array.getElem_of_mem hm
  have hjmem : idx / 2 ∈ List.range' ([:messages.size / 2] : Std.Legacy.Range).start
      ([:messages.size / 2] : Std.Legacy.Range).size ([:messages.size / 2] : Std.Legacy.Range).step := by
    simp only [List.mem_range', Std.Legacy.Range.size]
    exact ⟨idx / 2, by omega, by omega⟩
  obtain ⟨pull, push, hpull, hpush, hpull3, hpush3⟩ := hallPairs (idx / 2) hjmem
  by_cases hpar : idx % 2 = 0
  · have heq : 2 * (idx / 2) = idx := by omega
    rw [heq, Array.getElem?_eq_getElem hidx] at hpull
    cases Option.some.inj hpull
    exact hpull3
  · have heq : 2 * (idx / 2) + 1 = idx := by omega
    rw [heq, Array.getElem?_eq_getElem hidx] at hpush
    cases Option.some.inj hpush
    exact hpush3

/-- **Unconditional Batch Coverage under `v7BatchBounds` (`v7BatchPreambleOkWith_within_v7BatchBounds`):**
Every batch preamble admitted by `v7BatchPreambleOkWith policy false 0 0 sys pb = true`
(with `sys.maxLogDegree = v7MaxLogDegree sys.fri.logBlowup false`) satisfies BOTH
`PreOk sys (v7BatchBounds sys pb.batch.preamble) pb.batch.preamble` AND
`RowBudgetOk sys (v7BatchBounds sys pb.batch.preamble) pb.batch.preamble`, including
multi-claim shards (`hdr.claims.size > 1`) and long claims (`c.size > lenKey`). -/
theorem v7BatchPreambleOkWith_within_v7BatchBounds {P : Type} {policy : V7RomPolicy}
    {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hmaxEq : sys.maxLogDegree = v7MaxLogDegree sys.fri.logBlowup false)
    (hpre : v7BatchPreambleOkWith policy false 0 0 sys pb = true) :
    let B := v7BatchBounds sys pb.batch.preamble
    PreOk sys B pb.batch.preamble ∧
    RowBudgetOk sys B pb.batch.preamble ∧
    (∀ hdr ∈ pb.batch.preamble.headers,
      hdr.claims.size ≤ B.claims ∧
      ∀ c ∈ hdr.claims, c.size ≤ B.len) ∧
    (∀ m ∈ pb.batch.preamble.messages, m.args.size ≤ B.len) := by
  have hg := v7BatchPreambleOkWith_sound hpre
  have hclos := checkClosurePairsV7_sound hg.2.2.2.2.2.2.2.2.1
  have hhdrAll := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hclaimsLe : ∀ hdr ∈ pb.batch.preamble.headers,
      hdr.claims.size ≤ (v7BatchBounds sys pb.batch.preamble).claims := fun hdr hmem => by
    unfold v7BatchBounds v7PreambleMaxShardClaims
    exact (array_foldl_max_ge_mem (fun h : ShardHeader Goldilocks Digest64 => h.claims.size)
      pb.batch.preamble.headers hmem).trans (Nat.le_max_right _ _)
  have hclaimLenLe : ∀ hdr ∈ pb.batch.preamble.headers, ∀ c ∈ hdr.claims,
      c.size ≤ (v7BatchBounds sys pb.batch.preamble).len := fun hdr hmem c hc => by
    unfold v7BatchBounds v7PreambleMaxClaimLen
    dsimp only
    have h1 := array_foldl_nested_max_ge_mem (fun h : ShardHeader Goldilocks Digest64 => h.claims)
      (fun cl : Array Goldilocks => cl.size) pb.batch.preamble.headers hmem hc
    exact h1.trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hmsgLenLe : ∀ m ∈ pb.batch.preamble.messages,
      m.args.size ≤ (v7BatchBounds sys pb.batch.preamble).len := fun m hm => by
    have h3 : m.args.size = 3 := hclos.2.2 m hm
    unfold v7BatchBounds V7_MIN_MESSAGE_LEN
    dsimp only
    omega
  have hPreOk : PreOk sys (v7BatchBounds sys pb.batch.preamble) pb.batch.preamble := {
    shards := Nat.le_refl _
    header := fun hdr hmem => {
      active := (hhdrAll hdr hmem).1
      logDegrees := (hhdrAll hdr hmem).2.2.1
      logDegree_le := fun pos => by
        by_cases hpos : pos < hdr.logDegrees.size
        · have hlt : pos < (activeIndices hdr.active).length := by
            rw [← (hhdrAll hdr hmem).2.2.1]; exact hpos
          have hpMem : ((activeIndices hdr.active)[pos]'hlt, pos) ∈ (activeIndices hdr.active).zipIdx :=
            List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hlt)
          have hle := ((hhdrAll hdr hmem).2.2.2.2 _ hpMem).2.1
          rw [hmaxEq]; exact hle
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hpos),
            Option.getD_none]
          exact Nat.zero_le _
      claims := hclaimsLe hdr hmem
      claim_len := hclaimLenLe hdr hmem }
    messages := Nat.le_refl _
    message_len := hmsgLenLe }
  have hRowOk : RowBudgetOk sys (v7BatchBounds sys pb.batch.preamble) pb.batch.preamble := {
    rows := Nat.le_refl _
    lookupRows := Nat.le_refl _ }
  exact ⟨hPreOk, hRowOk, fun hdr hmem => ⟨hclaimsLe hdr hmem, hclaimLenLe hdr hmem⟩, hmsgLenLe⟩

/-- Exact equality between `lenBound sys (v7BatchBounds sys pre)` and `v7BatchPreambleOkWith`'s
`maxLen = max (max V7_MIN_MESSAGE_LEN maxLk) (v7PreambleMaxClaimLen pre)`. -/
theorem lenBound_v7BatchBounds_eq (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) :
    lenBound sys (v7BatchBounds sys pre) =
      max (max V7_MIN_MESSAGE_LEN (sys.circuits.foldl (fun acc c =>
        c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0))
        (v7PreambleMaxClaimLen pre) := by
  unfold lenBound v7BatchBounds
  dsimp only
  have hmaxLkEq :
      (sys.circuits.toList.map fun c =>
        (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr max 0 =
      sys.circuits.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0 := by
    have hnest : ∀ (l : List (Circuit Goldilocks)) (init : Nat),
        l.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) init =
        max init ((l.map fun c => (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr max 0) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a tl ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.foldr_cons, ih]
        rw [← Array.foldl_toList, list_foldl_max_eq_foldr_max]
        omega
    rw [← Array.foldl_toList, hnest]
    simp
  rw [hmaxLkEq]
  omega

/-- **Unconditional Rectangular Item-Length Budget (`v7BatchPreambleOkWith_rectBudget`):**
Because `v7BatchPreambleOkWith` directly enforces `2 * rectItems * maxLen ≤ V7_ROUND_BUDGET`
for `rectItems = headers.size * max 1 maxShardClaims + messages.size + unweightedLookupRows`,
`2 * rowItemBound (v7BatchBounds sys pb.batch.preamble) * lenBound sys (v7BatchBounds sys pb.batch.preamble) ≤ V7_ROUND_BUDGET`
holds **unconditionally** for EVERY batch preamble accepted by `v7BatchPreambleOkWith`
(including arbitrary heterogeneous multi-shard claim shapes). -/
theorem v7BatchPreambleOkWith_rectBudget {P : Type} {policy : V7RomPolicy} {isZk : Bool}
    {minLogDegree randomizerWidth : Nat} {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hpre : v7BatchPreambleOkWith policy isZk minLogDegree randomizerWidth sys pb = true) :
    2 * rowItemBound (v7BatchBounds sys pb.batch.preamble) *
      lenBound sys (v7BatchBounds sys pb.batch.preamble) ≤ V7_ROUND_BUDGET := by
  have hc := v7BatchPreambleOkWith_sound_core hpre
  rw [lenBound_v7BatchBounds_eq]
  have hrowEq : rowItemBound (v7BatchBounds sys pb.batch.preamble) =
      pb.batch.preamble.headers.size *
        max 1 (pb.batch.preamble.headers.foldl (fun acc h => max acc h.claims.size) 0) +
        pb.batch.preamble.messages.size +
        Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble := by
    unfold rowItemBound v7BatchBounds v7PreambleMaxShardClaims
    dsimp only
    omega
  rw [hrowEq]
  exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1


/-- Automatic discharge of `hRectBudget` for ANY batch whose shards have uniform claim count
(including ALL single-shard batches with arbitrary claim counts and lengths, and ALL multi-shard
batches where every shard carries the same number of claims `0`, `1`, or `c`). -/
theorem v7BatchBounds_rectBudget_of_uniform_claims {P : Type} {policy : V7RomPolicy}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (hpre : v7BatchPreambleOkWith policy false 0 0 k.sys pb = true)
    (hUniform : ∀ hdr ∈ pb.batch.preamble.headers,
      hdr.claims.size = v7PreambleMaxShardClaims pb.batch.preamble) :
    2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET := by
  have _ := hvk
  have hpg := v7BatchPreambleOkWith_sound hpre
  have hclos := checkClosurePairsV7_sound hpg.2.2.2.2.2.2.2.2.1
  rw [lenBound_v7BatchBounds_eq]
  by_cases hzero : v7PreambleMaxShardClaims pb.batch.preamble = 0
  · have hmaxLen0 : v7PreambleMaxClaimLen pb.batch.preamble = 0 := by
      unfold v7PreambleMaxClaimLen
      have hfold : ∀ (hs : List (ShardHeader Goldilocks Digest64)) (init : Nat),
          (∀ h ∈ hs, h.claims.size = 0) →
          hs.foldl (fun acc h => h.claims.foldl (fun a cl => max a cl.size) acc) init = init := by
        intro hs
        induction hs with
        | nil => intro init _; rfl
        | cons hd tl ih =>
          intro init hall
          have hhd0 : hd.claims.size = 0 := hall hd List.mem_cons_self
          have hhdNil : hd.claims.toList = [] := by
            cases hcl : hd.claims.toList with
            | nil => rfl
            | cons _ _ =>
              have := Array.length_toList (xs := hd.claims)
              rw [hcl] at this; simp at this; omega
          simp only [List.foldl_cons]
          rw [← Array.foldl_toList, hhdNil, List.foldl_nil]
          exact ih init fun x hx => hall x (List.mem_cons_of_mem hd hx)
      rw [← Array.foldl_toList]
      exact hfold pb.batch.preamble.headers.toList 0 fun h hm =>
        (hUniform h (Array.mem_toList_iff.mp hm)).trans hzero
    rw [hmaxLen0, Nat.max_zero]
    let lenKey := max V7_MIN_MESSAGE_LEN (k.sys.circuits.foldl (fun acc c =>
      c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)
    let maxItems := min (V7_ROUND_BUDGET / (2 * lenKey)) (Goldilocks.order - 1)
    have hshLe : pb.batch.preamble.headers.size ≤ V7_ADMISSION_SHARDS := by
      have := hpg.2.1; unfold V7_MAX_BATCH_SHARDS V7_ADMISSION_SHARDS at *; omega
    have hmsgLe : pb.batch.preamble.messages.size ≤ 2 * MAX_CLOSURE_PAIRS := hclos.2.1
    have hlrLe : Admissible.preambleRows (fun c => c.graph.lookups.size) k.sys pb.batch.preamble ≤
        maxItems - V7_FIXED_ITEMS := hpg.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlrPos : 0 < maxItems - V7_FIXED_ITEMS := hpg.2.2.2.2.2.2.2.2.2.2.1
    have hitemLe : rowItemBound (v7BatchBounds k.sys pb.batch.preamble) ≤ maxItems := by
      unfold rowItemBound v7BatchBounds V7_FIXED_ITEMS at *
      dsimp only
      rw [hzero]
      simp only [Nat.max_zero, Nat.mul_one]
      omega
    have hmaxItemsLe : 2 * maxItems * lenKey ≤ V7_ROUND_BUDGET := by
      have h1 : maxItems ≤ V7_ROUND_BUDGET / (2 * lenKey) := Nat.min_le_left _ _
      have h2 := Nat.mul_le_mul_left (2 * lenKey) h1
      have h3 := Nat.mul_div_le V7_ROUND_BUDGET (2 * lenKey)
      have hcomm : 2 * maxItems * lenKey = 2 * lenKey * maxItems := by ring
      rw [hcomm]
      exact h2.trans h3
    exact (Nat.mul_le_mul_right lenKey (Nat.mul_le_mul_left 2 hitemLe)).trans hmaxItemsLe
  · have htotEq : pb.batch.preamble.headers.foldl (fun acc h => acc + h.claims.size) 0 =
        pb.batch.preamble.headers.size * v7PreambleMaxShardClaims pb.batch.preamble := by
      have hsum : ∀ (hs : List (ShardHeader Goldilocks Digest64)) (c init : Nat),
          (∀ h ∈ hs, h.claims.size = c) →
          hs.foldl (fun acc h => acc + h.claims.size) init = init + hs.length * c := by
        intro hs
        induction hs with
        | nil => intro c init _; simp
        | cons hd tl ih =>
          intro c init hall
          simp only [List.foldl_cons, List.length_cons, hall hd List.mem_cons_self]
          rw [ih c (init + c) (fun x hx => hall x (List.mem_cons_of_mem hd hx))]
          rw [Nat.succ_mul]
          omega
      rw [← Array.foldl_toList, hsum _ _ 0 (fun h hm => hUniform h (Array.mem_toList_iff.mp hm))]
      simp
    have hrowEq : rowItemBound (v7BatchBounds k.sys pb.batch.preamble) =
        pb.batch.preamble.headers.foldl (fun acc h => acc + h.claims.size) 0 +
          pb.batch.preamble.messages.size +
          Admissible.preambleRows (fun c => c.graph.lookups.size) k.sys pb.batch.preamble := by
      unfold rowItemBound v7BatchBounds
      dsimp only
      have hmax1 : max 1 (v7PreambleMaxShardClaims pb.batch.preamble) =
          v7PreambleMaxShardClaims pb.batch.preamble := by omega
      rw [hmax1, htotEq]
      omega
    rw [hrowEq]
    exact hpg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Automatic discharge of `hRectBudget` for ANY single-shard batch (`headers.size = 1`),
with arbitrary claim count and arbitrary claim length. -/
theorem v7BatchBounds_rectBudget_of_single_shard {P : Type} {policy : V7RomPolicy}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (hpre : v7BatchPreambleOkWith policy false 0 0 k.sys pb = true)
    (h1 : pb.batch.preamble.headers.size = 1) :
    2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET := by
  refine v7BatchBounds_rectBudget_of_uniform_claims hvk hpre fun hdr hmem => ?_
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hmem
  have hi0 : i = 0 := by omega
  subst hi0
  unfold v7PreambleMaxShardClaims
  have htl : pb.batch.preamble.headers.toList = [pb.batch.preamble.headers[0]'hi] := by
    cases hl : pb.batch.preamble.headers.toList with
    | nil => have := Array.length_toList (xs := pb.batch.preamble.headers); rw [hl] at this; simp at this; omega
    | cons a tl =>
      cases tl with
      | nil =>
        have h0 : a = pb.batch.preamble.headers[0]'hi := by
          have := congrArg (fun l => l[0]?) hl
          simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hi, List.getElem?_cons_zero] at this
          exact Option.some.inj this.symm
        rw [h0]
      | cons _ _ =>
        have := Array.length_toList (xs := pb.batch.preamble.headers)
        rw [hl] at this; simp at this; omega
  rw [← Array.foldl_toList, htl]
  simp

/-- Automatic discharge of `hRectBudget` for ANY batch in the canonical single-or-zero-claim
short-claim regime (`maxShardClaims ≤ 1` and `maxClaimLen ≤ max V7_MIN_MESSAGE_LEN maxLk`),
even with heterogeneous `0`/`1` claims across up to `4,096` shards. -/
theorem v7BatchBounds_rectBudget_of_canonical_claims {P : Type} {policy : V7RomPolicy}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (hpre : v7BatchPreambleOkWith policy false 0 0 k.sys pb = true)
    (hclLe1 : v7PreambleMaxShardClaims pb.batch.preamble ≤ 1)
    (hlenLe : v7PreambleMaxClaimLen pb.batch.preamble ≤
      max V7_MIN_MESSAGE_LEN (k.sys.circuits.foldl (fun acc c =>
        c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)) :
    2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET := by
  have _ := hvk
  have hpg := v7BatchPreambleOkWith_sound hpre
  have hclos := checkClosurePairsV7_sound hpg.2.2.2.2.2.2.2.2.1
  rw [lenBound_v7BatchBounds_eq]
  let lenKey := max V7_MIN_MESSAGE_LEN (k.sys.circuits.foldl (fun acc c =>
    c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)
  have hmaxEq : max lenKey (v7PreambleMaxClaimLen pb.batch.preamble) = lenKey :=
    Nat.max_eq_left hlenLe
  change 2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      max lenKey (v7PreambleMaxClaimLen pb.batch.preamble) ≤ V7_ROUND_BUDGET
  rw [hmaxEq]
  let maxItems := min (V7_ROUND_BUDGET / (2 * lenKey)) (Goldilocks.order - 1)
  have hshLe : pb.batch.preamble.headers.size ≤ V7_ADMISSION_SHARDS := by
    have := hpg.2.1; unfold V7_MAX_BATCH_SHARDS V7_ADMISSION_SHARDS at *; omega
  have hmsgLe : pb.batch.preamble.messages.size ≤ 2 * MAX_CLOSURE_PAIRS := hclos.2.1
  have hlrLe : Admissible.preambleRows (fun c => c.graph.lookups.size) k.sys pb.batch.preamble ≤
      maxItems - V7_FIXED_ITEMS := hpg.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlrPos : 0 < maxItems - V7_FIXED_ITEMS := hpg.2.2.2.2.2.2.2.2.2.2.1
  have hitemLe : rowItemBound (v7BatchBounds k.sys pb.batch.preamble) ≤ maxItems := by
    unfold rowItemBound v7BatchBounds V7_FIXED_ITEMS at *
    dsimp only
    have hcl1 : max 1 (v7PreambleMaxShardClaims pb.batch.preamble) = 1 := by omega
    rw [hcl1, Nat.mul_one]
    omega
  have hmaxItemsLe : 2 * maxItems * lenKey ≤ V7_ROUND_BUDGET := by
    have h1 : maxItems ≤ V7_ROUND_BUDGET / (2 * lenKey) := Nat.min_le_left _ _
    have h2 := Nat.mul_le_mul_left (2 * lenKey) h1
    have h3 := Nat.mul_div_le V7_ROUND_BUDGET (2 * lenKey)
    have hcomm : 2 * maxItems * lenKey = 2 * lenKey * maxItems := by ring
    rw [hcomm]
    exact h2.trans h3
  exact (Nat.mul_le_mul_right lenKey (Nat.mul_le_mul_left 2 hitemLe)).trans hmaxItemsLe

end Ix.Cert.MultiStark.V7PureVerifierSound
