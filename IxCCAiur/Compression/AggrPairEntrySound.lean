import IxCCAiur.Compression.AggrPairEntry
import IxCCAiur.Compression.AggregateSpec

/-!
# Soundness Proofs for Specialized Pair-Merge Entries (`AggrPairEntry`)

Establishes exact equivalence and soundness for all eight specialized hot pair-merge entrypoints:
- Shapes `2..5` (`verifyPairFlat` / `verifyPairFlat{Ixvm,Aggr}{Ixvm,Aggr}`): flat canonical pair
  fold with cross-discharge and axiom merge.
- Shapes `6..9` (`verifyPairTree` / `verifyPairTree{Ixvm,Aggr}{Ixvm,Aggr}`): structural Merkle
  pair fold with v1 counted path-table decoding (`decodePaths`).

Every accepted specialized call yields:
1. Exact single-byte shape hint match (`hint = .cons shape .nil`),
2. For structural merges, a decoded canonical `PathTable` (`decodePaths pathsBytes = some paths`),
3. Full structured aggregation entry acceptance (`VerifierEntries.verifyAggregation = 1`), and
4. The complete semantic postcondition (`AggregateSpec.AggregateStepAccepted`).
-/

set_option autoImplicit false

open StarkWire AggregatePure

namespace AggrPairEntry

private theorem kindOk_iff (k : Nat) : kindOk k = true ↔ k = 0 ∨ k = 1 := by
  simp [kindOk]

private theorem pairFlatBranch (ad od : Digest32Words) (w : AggrStepWitness)
    (leftKind rightKind : Nat) (hl : leftKind = 0 ∨ leftKind = 1) (hr : rightKind = 0 ∨ rightKind = 1)
    (hs : w.shape = pairFlatShape leftKind rightKind) :
    verifyAggregateStep ad od w =
      (if (parseAllowedBlob ad w.allowedBytes).ok == 0 then 0 else
        verifyShapePairFlat 1 leftKind rightKind (parseAllowedBlob ad w.allowedBytes).val ad od w) := by
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, pairFlatShape,
      show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, pairFlatShape,
      show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
      show (3 == 2) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, pairFlatShape,
      show (4 == 0) = false from rfl, show (4 == 1) = false from rfl,
      show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, pairFlatShape,
      show (5 == 0) = false from rfl, show (5 == 1) = false from rfl,
      show (5 == 2) = false from rfl, show (5 == 3) = false from rfl,
      show (5 == 4) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem pairTreeBranch (ad od : Digest32Words) (w : AggrStepWitness)
    (leftKind rightKind : Nat) (hl : leftKind = 0 ∨ leftKind = 1) (hr : rightKind = 0 ∨ rightKind = 1)
    (hs : w.shape = pairTreeShape leftKind rightKind) :
    verifyAggregateStep ad od w =
      (if (parseAllowedBlob ad w.allowedBytes).ok == 0 then 0 else
        verifyShapePairStructural 1 leftKind rightKind (parseAllowedBlob ad w.allowedBytes).val ad od w) := by
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, pairTreeShape,
      show (6 == 0) = false from rfl, show (6 == 1) = false from rfl,
      show (6 == 2) = false from rfl, show (6 == 3) = false from rfl,
      show (6 == 4) = false from rfl, show (6 == 5) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, pairTreeShape,
      show (7 == 0) = false from rfl, show (7 == 1) = false from rfl,
      show (7 == 2) = false from rfl, show (7 == 3) = false from rfl,
      show (7 == 4) = false from rfl, show (7 == 5) = false from rfl,
      show (7 == 6) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, pairTreeShape,
      show (8 == 0) = false from rfl, show (8 == 1) = false from rfl,
      show (8 == 2) = false from rfl, show (8 == 3) = false from rfl,
      show (8 == 4) = false from rfl, show (8 == 5) = false from rfl,
      show (8 == 6) = false from rfl, show (8 == 7) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, pairTreeShape,
      show (9 == 0) = false from rfl, show (9 == 1) = false from rfl,
      show (9 == 2) = false from rfl, show (9 == 3) = false from rfl,
      show (9 == 4) = false from rfl, show (9 == 5) = false from rfl,
      show (9 == 6) = false from rfl, show (9 == 7) = false from rfl,
      show (9 == 8) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem guardAccepts (tag : Bool) (result : Nat) :
    (if tag then result else 0) = 1 ↔ tag = true ∧ result = 1 := by
  cases tag <;> simp

theorem supported_of_pairFlat_accepted {leftKind rightKind : Nat} {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList}
    (h : verifyPairFlat leftKind rightKind ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut = 1) :
    (leftKind = 0 ∨ leftKind = 1) ∧ (rightKind = 0 ∨ rightKind = 1) := by
  unfold verifyPairFlat at h
  cases hlk : kindOk leftKind with
  | false => simp [hlk] at h
  | true =>
    cases hrk : kindOk rightKind with
    | false => simp [hlk, hrk] at h
    | true => exact ⟨(kindOk_iff leftKind).mp hlk, (kindOk_iff rightKind).mp hrk⟩

theorem supported_of_pairTree_accepted {leftKind rightKind : Nat} {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList}
    (h : verifyPairTree leftKind rightKind ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes = 1) :
    (leftKind = 0 ∨ leftKind = 1) ∧ (rightKind = 0 ∨ rightKind = 1) := by
  unfold verifyPairTree at h
  cases hlk : kindOk leftKind with
  | false => simp [hlk] at h
  | true =>
    cases hrk : kindOk rightKind with
    | false => simp [hlk, hrk] at h
    | true => exact ⟨(kindOk_iff leftKind).mp hlk, (kindOk_iff rightKind).mp hrk⟩

/-- Exact acceptance characterization for specialized flat canonical pair merges (shapes `2..5`). -/
theorem verifyPairFlat_accepts (leftKind rightKind : Nat)
    (hl : leftKind = 0 ∨ leftKind = 1) (hr : rightKind = 0 ∨ rightKind = 1)
    (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList) :
    verifyPairFlat leftKind rightKind ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
        pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut = 1 ↔
      hint = .cons (pairFlatShape leftKind rightKind) .nil ∧
      verifyAggregateStep ad od
        (pairFlatWitness leftKind rightKind allowed key0 claims0 proof0 key1 claims1 proof1
          pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut) = 1 := by
  have hlk : kindOk leftKind = true := (kindOk_iff leftKind).mpr hl
  have hrk : kindOk rightKind = true := (kindOk_iff rightKind).mpr hr
  unfold verifyPairFlat
  rw [hlk, hrk, Bool.true_and, Bool.true_and]
  let w := pairFlatWitness leftKind rightKind allowed key0 claims0 proof0 key1 claims1 proof1
    pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut
  have hstep := pairFlatBranch ad od w leftKind rightKind hl hr rfl
  let pa := parseAllowedBlob ad allowed
  have guard := guardAccepts (hintIs (pairFlatShape leftKind rightKind) hint)
    (if pa.ok == 0 then 0 else verifyShapePairFlat 1 leftKind rightKind pa.val ad od w)
  constructor
  · intro h
    obtain ⟨ht, hres⟩ := guard.mp h
    exact ⟨(hintIs_iff _ hint).mp ht, hstep.trans hres⟩
  · rintro ⟨ht, hres⟩
    exact guard.mpr ⟨(hintIs_iff _ hint).mpr ht, hstep.symm.trans hres⟩

/-- Exact acceptance characterization for specialized structural Merkle pair merges (shapes `6..9`). -/
theorem verifyPairTree_accepts (leftKind rightKind : Nat)
    (hl : leftKind = 0 ∨ leftKind = 1) (hr : rightKind = 0 ∨ rightKind = 1)
    (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList) :
    verifyPairTree leftKind rightKind ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
        pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes = 1 ↔
      hint = .cons (pairTreeShape leftKind rightKind) .nil ∧
      ∃ paths : PathTable,
        decodePaths pathsBytes = some paths ∧
        verifyAggregateStep ad od
          (pairTreeWitness leftKind rightKind allowed key0 claims0 proof0 key1 claims1 proof1
            pre0 pre1 output asmL asmR asmOut axL axR axOut paths) = 1 := by
  have hlk : kindOk leftKind = true := (kindOk_iff leftKind).mpr hl
  have hrk : kindOk rightKind = true := (kindOk_iff rightKind).mpr hr
  unfold verifyPairTree
  rw [hlk, hrk, Bool.true_and, Bool.true_and]
  have guard := guardAccepts (hintIs (pairTreeShape leftKind rightKind) hint)
    (match decodePaths pathsBytes with
     | none => 0
     | some paths =>
       let pa := parseAllowedBlob ad allowed
       if pa.ok == 0 then 0 else
         verifyShapePairStructural 1 leftKind rightKind pa.val ad od
           (pairTreeWitness leftKind rightKind allowed key0 claims0 proof0 key1 claims1 proof1
             pre0 pre1 output asmL asmR asmOut axL axR axOut paths))
  constructor
  · intro h
    obtain ⟨ht, hres⟩ := guard.mp h
    cases hd : decodePaths pathsBytes with
    | none => simp [hd] at hres
    | some paths =>
      simp only [hd] at hres
      have hstep := pairTreeBranch ad od
        (pairTreeWitness leftKind rightKind allowed key0 claims0 proof0 key1 claims1 proof1
          pre0 pre1 output asmL asmR asmOut axL axR axOut paths)
        leftKind rightKind hl hr rfl
      exact ⟨(hintIs_iff _ hint).mp ht, paths, rfl, hstep.trans hres⟩
  · rintro ⟨ht, paths, hd, hres⟩
    apply guard.mpr
    refine ⟨(hintIs_iff _ hint).mpr ht, ?_⟩
    rw [hd]
    have hstep := pairTreeBranch ad od
      (pairTreeWitness leftKind rightKind allowed key0 claims0 proof0 key1 claims1 proof1
        pre0 pre1 output asmL asmR asmOut axL axR axOut paths)
      leftKind rightKind hl hr rfl
    exact hstep.symm.trans hres

private theorem aggrStreamsFit_of_pairStreamsFit {allowed key0 claims0 proof0 key1 claims1 proof1 : ByteList}
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    VerifierEntries.streamsFit key0 claims0 proof0 = true ∧
      VerifierEntries.streamsFit key1 claims1 proof1 = true := by
  simp only [pairStreamsFit, Bool.and_eq_true] at hf
  exact ⟨hf.1.2, hf.2⟩

/-- Soundness of specialized flat canonical pair merges (shapes `2..5`): acceptance with 40-bit
bounded streams implies exact hint tag, full `VerifierEntries.verifyAggregation = 1`, and
`AggregateSpec.AggregateStepAccepted`. -/
theorem verifyPairFlat_sound {leftKind rightKind : Nat} {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList}
    (h : verifyPairFlat leftKind rightKind ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut = 1)
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    let w := pairFlatWitness leftKind rightKind allowed key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut
    hint = .cons (pairFlatShape leftKind rightKind) .nil ∧
      VerifierEntries.verifyAggregation ad od w = 1 ∧
      AggregateSpec.AggregateStepAccepted ad od w := by
  dsimp only
  obtain ⟨hl, hr⟩ := supported_of_pairFlat_accepted h
  obtain ⟨ht, hs⟩ := (verifyPairFlat_accepts leftKind rightKind hl hr ad od allowed hint
    key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
    subjL subjR subjOut asmL asmR asmOut axL axR axOut).mp h
  obtain ⟨hf0, hf1⟩ := aggrStreamsFit_of_pairStreamsFit hf
  refine ⟨ht, (VerifierEntries.verifyAggregation_accepts _ _ _).mpr ⟨?_, hs⟩,
    AggregateSpec.verifyAggregateStep_sound hs⟩
  change ((VerifierEntries.streamsFit key0 claims0 proof0 &&
    VerifierEntries.streamsFit key1 claims1 proof1) &&
    VerifierEntries.streamsFit .nil .nil .nil) = true
  rw [hf0, hf1]
  rfl

/-- Soundness of specialized structural Merkle pair merges (shapes `6..9`): acceptance with 40-bit
bounded streams implies exact hint tag, a decoded canonical `PathTable`, full
`VerifierEntries.verifyAggregation = 1`, and `AggregateSpec.AggregateStepAccepted`. -/
theorem verifyPairTree_sound {leftKind rightKind : Nat} {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList}
    (h : verifyPairTree leftKind rightKind ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes = 1)
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    hint = .cons (pairTreeShape leftKind rightKind) .nil ∧
      ∃ paths : PathTable,
        decodePaths pathsBytes = some paths ∧
        let w := pairTreeWitness leftKind rightKind allowed key0 claims0 proof0 key1 claims1 proof1
          pre0 pre1 output asmL asmR asmOut axL axR axOut paths
        VerifierEntries.verifyAggregation ad od w = 1 ∧
        AggregateSpec.AggregateStepAccepted ad od w := by
  obtain ⟨hl, hr⟩ := supported_of_pairTree_accepted h
  obtain ⟨ht, paths, hd, hs⟩ := (verifyPairTree_accepts leftKind rightKind hl hr ad od allowed hint
    key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
    asmL asmR asmOut axL axR axOut pathsBytes).mp h
  obtain ⟨hf0, hf1⟩ := aggrStreamsFit_of_pairStreamsFit hf
  refine ⟨ht, paths, hd, (VerifierEntries.verifyAggregation_accepts _ _ _).mpr ⟨?_, hs⟩,
    AggregateSpec.verifyAggregateStep_sound hs⟩
  change ((VerifierEntries.streamsFit key0 claims0 proof0 &&
    VerifierEntries.streamsFit key1 claims1 proof1) &&
    VerifierEntries.streamsFit .nil .nil .nil) = true
  rw [hf0, hf1]
  rfl

/-! ### Concrete Single-Shape Soundness Corollaries (Shapes `2..9`) -/

theorem verifyPairFlatIxvmIxvm_sound {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList}
    (h : verifyPairFlatIxvmIxvm ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut = 1)
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    let w := pairFlatWitness 0 0 allowed key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut
    hint = .cons 2 .nil ∧ VerifierEntries.verifyAggregation ad od w = 1 ∧
      AggregateSpec.AggregateStepAccepted ad od w :=
  verifyPairFlat_sound h hf

theorem verifyPairFlatIxvmAggr_sound {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList}
    (h : verifyPairFlatIxvmAggr ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut = 1)
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    let w := pairFlatWitness 0 1 allowed key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut
    hint = .cons 3 .nil ∧ VerifierEntries.verifyAggregation ad od w = 1 ∧
      AggregateSpec.AggregateStepAccepted ad od w :=
  verifyPairFlat_sound h hf

theorem verifyPairFlatAggrIxvm_sound {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList}
    (h : verifyPairFlatAggrIxvm ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut = 1)
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    let w := pairFlatWitness 1 0 allowed key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut
    hint = .cons 4 .nil ∧ VerifierEntries.verifyAggregation ad od w = 1 ∧
      AggregateSpec.AggregateStepAccepted ad od w :=
  verifyPairFlat_sound h hf

theorem verifyPairFlatAggrAggr_sound {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList}
    (h : verifyPairFlatAggrAggr ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut = 1)
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    let w := pairFlatWitness 1 1 allowed key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut
    hint = .cons 5 .nil ∧ VerifierEntries.verifyAggregation ad od w = 1 ∧
      AggregateSpec.AggregateStepAccepted ad od w :=
  verifyPairFlat_sound h hf

theorem verifyPairTreeIxvmIxvm_sound {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList}
    (h : verifyPairTreeIxvmIxvm ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes = 1)
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    hint = .cons 6 .nil ∧
      ∃ paths : PathTable,
        decodePaths pathsBytes = some paths ∧
        let w := pairTreeWitness 0 0 allowed key0 claims0 proof0 key1 claims1 proof1
          pre0 pre1 output asmL asmR asmOut axL axR axOut paths
        VerifierEntries.verifyAggregation ad od w = 1 ∧
        AggregateSpec.AggregateStepAccepted ad od w :=
  verifyPairTree_sound h hf

theorem verifyPairTreeIxvmAggr_sound {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList}
    (h : verifyPairTreeIxvmAggr ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes = 1)
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    hint = .cons 7 .nil ∧
      ∃ paths : PathTable,
        decodePaths pathsBytes = some paths ∧
        let w := pairTreeWitness 0 1 allowed key0 claims0 proof0 key1 claims1 proof1
          pre0 pre1 output asmL asmR asmOut axL axR axOut paths
        VerifierEntries.verifyAggregation ad od w = 1 ∧
        AggregateSpec.AggregateStepAccepted ad od w :=
  verifyPairTree_sound h hf

theorem verifyPairTreeAggrIxvm_sound {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList}
    (h : verifyPairTreeAggrIxvm ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes = 1)
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    hint = .cons 8 .nil ∧
      ∃ paths : PathTable,
        decodePaths pathsBytes = some paths ∧
        let w := pairTreeWitness 1 0 allowed key0 claims0 proof0 key1 claims1 proof1
          pre0 pre1 output asmL asmR asmOut axL axR axOut paths
        VerifierEntries.verifyAggregation ad od w = 1 ∧
        AggregateSpec.AggregateStepAccepted ad od w :=
  verifyPairTree_sound h hf

theorem verifyPairTreeAggrAggr_sound {ad od : Digest32Words}
    {allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList}
    (h : verifyPairTreeAggrAggr ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
      pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes = 1)
    (hf : pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 = true) :
    hint = .cons 9 .nil ∧
      ∃ paths : PathTable,
        decodePaths pathsBytes = some paths ∧
        let w := pairTreeWitness 1 1 allowed key0 claims0 proof0 key1 claims1 proof1
          pre0 pre1 output asmL asmR asmOut axL axR axOut paths
        VerifierEntries.verifyAggregation ad od w = 1 ∧
        AggregateSpec.AggregateStepAccepted ad od w :=
  verifyPairTree_sound h hf

/-! ### Axiom Audit Fences -/

section AxiomFences

/-- info: 'AggrPairEntry.verifyPairFlat_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyPairFlat_sound

/-- info: 'AggrPairEntry.verifyPairTree_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyPairTree_sound

/-- info: 'AggrPairEntry.verifyPairFlatIxvmIxvm_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyPairFlatIxvmIxvm_sound

/-- info: 'AggrPairEntry.verifyPairFlatAggrAggr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyPairFlatAggrAggr_sound

/-- info: 'AggrPairEntry.verifyPairTreeIxvmIxvm_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyPairTreeIxvmIxvm_sound

/-- info: 'AggrPairEntry.verifyPairTreeAggrAggr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyPairTreeAggrAggr_sound

end AxiomFences

end AggrPairEntry
