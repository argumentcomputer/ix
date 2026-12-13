import IxCCAiur.Compression.Refine.Pcs.MmcsBridge

/-! # The rows the query loop collects (`Refine.Pcs.QueryRows`)

The mirror's query loop (`queryLoop`) collects, per query, the rows the commit phase later
checks against its commitments: one row per folding step, the flattened evaluations of the
coset (`flatten2`, `flatten4`, `flatten8`), so at most `24` words each. There is at most one
list of rows per query index. -/

set_option autoImplicit false

namespace Refine.Pcs

open StarkWire CompressWrapPure

theorem flatten2_len (a b : ExtGl) : (flatten2 a b).toL.length = 6 := by
  simp [flatten2, flattenExtOnto, U64List.toL]

theorem flatten4_len (a b c d : ExtGl) : (flatten4 a b c d).toL.length = 12 := by
  simp [flatten4, flattenExtOnto, U64List.toL]

theorem flatten8_len (a b c d e f g k : ExtGl) : (flatten8 a b c d e f g k).toL.length = 24 := by
  simp [flatten8, flattenExtOnto, U64List.toL]

/-- Every row a query's folding collects has at most `24` words. -/
theorem verifyQueryMulti_rows : ∀ (openings : ExtGlListList) (folded : ExtGl) (betas : ExtGlList)
    (arities : NatList) (domIdx : BitList) (logCur : Nat) (roRest : RollBucketList)
    (logFinal maxLogArity : Nat),
    ∀ row ∈ (verifyQueryMulti folded betas openings arities domIdx logCur roRest logFinal
      maxLogArity).rows.toL, row.toL.length ≤ 24
  | .nil, folded, betas, arities, domIdx, logCur, roRest, logFinal, maxLogArity => by
    intro row hrow
    simp only [verifyQueryMulti] at hrow
    repeat' split at hrow
    all_goals simp [U64ListList.toL] at hrow
  | .cons sibs opRest, folded, betas, arities, domIdx, logCur, roRest, logFinal, maxLogArity => by
    intro row hrow
    simp only [verifyQueryMulti] at hrow
    repeat' split at hrow
    all_goals
      simp only [U64ListList.toL, List.mem_cons, List.not_mem_nil] at hrow
    all_goals
      first
      | exact absurd hrow id
      | (rcases hrow with rfl | hrow
         · simp only [flatten2_len, flatten4_len, flatten8_len]; omega
         · exact verifyQueryMulti_rows opRest _ _ _ _ _ _ _ _ row hrow)

theorem verifyOneQuery_rows (idxBits : BitList) (rowsS1 rowsS2 rowsQ rowsP : U64ListList)
    (qSibs : ExtGlListList) (arities : NatList) (initBuckets : BucketList)
    (heightInfos : HeightInfoList) (colWs : ExtGlList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt)
    (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logGmax logFinal maxLogArity : Nat) (betas finalPoly : ExtGlList)
    (pinning : Nat) (z0 : ExtGl) :
    ∀ row ∈ (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets
      heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
      logGmax logFinal maxLogArity betas finalPoly pinning z0).rows.toL, row.toL.length ≤ 24 := by
  intro row hrow
  simp only [verifyOneQuery] at hrow
  repeat' split at hrow
  all_goals first
    | simp [U64ListList.toL] at hrow
    | exact verifyQueryMulti_rows _ _ _ _ _ _ _ _ _ row hrow

/-- **The query loop's rows** are narrow, and there is at most one list of rows per query. -/
theorem queryLoop_rows : ∀ (indices : BitListList) (s1rows s2rows qrows prows : U64List3)
    (stepSibs : OpenedRound) (arities : NatList) (initBuckets : BucketList)
    (heightInfos : HeightInfoList) (colWs : ExtGlList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt)
    (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logGmax logFinal maxLogArity : Nat) (betas finalPoly : ExtGlList)
    (pinning : Nat) (z0 : ExtGl),
    RowsNarrow (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets
      heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
      logGmax logFinal maxLogArity betas finalPoly pinning z0).allRows ∧
    u64List3Len (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets
      heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
      logGmax logFinal maxLogArity betas finalPoly pinning z0).allRows ≤ bitListListLen indices
  | .nil, s1rows, s2rows, qrows, prows, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _ => by
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [queryLoop] at hq
      repeat' split at hq
      all_goals simp [U64List3.toL] at hq
    · simp only [queryLoop]
      repeat' split
      all_goals simp [u64List3Len]
  | .cons idxBits irest, s1rows, s2rows, qrows, prows, stepSibs, arities, initBuckets,
      heightInfos, colWs, stage1, stage2, qOpened, prepOpt, prepIndices, logDegrees, zeta,
      logBlowup, logGmax, logFinal, maxLogArity, betas, finalPoly, pinning, z0 => by
    refine ⟨?_, ?_⟩
    · intro q hq row hrow
      simp only [queryLoop] at hq
      repeat' split at hq
      all_goals simp only [U64List3.toL, List.mem_cons, List.not_mem_nil] at hq
      all_goals
        first
        | exact absurd hq id
        | (rcases hq with rfl | hq
           · exact lt_of_le_of_lt (verifyOneQuery_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               _ _ _ _ row hrow) (by norm_num)
           · exact (queryLoop_rows irest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 q hq
               row hrow)
    · simp only [queryLoop]
      repeat' split
      all_goals
        first
        | (simp only [u64List3Len, bitListListLen]; omega)
        | (simp only [u64List3Len, bitListListLen]
           exact Nat.add_le_add_left
             (queryLoop_rows irest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2 1)

end Refine.Pcs
