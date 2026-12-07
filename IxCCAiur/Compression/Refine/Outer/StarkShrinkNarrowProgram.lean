import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCore
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowObsPcsHelpers
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowObsPcsEntry
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowObsSv

/-! # Prepared `StarkShrinkNarrow.recursionProgram`, world transfer, `Blake3Narrow` delta, and `.obs` shards

Re-export barrel combining the core module (`StarkShrinkNarrowCore`) and the 3 parallel `.obs`
path-lemma shards (`StarkShrinkNarrowObsPcsHelpers`, `StarkShrinkNarrowObsPcsEntry`,
`StarkShrinkNarrowObsSv`) so all downstream consumers import `StarkShrinkNarrowProgram` with
zero changes. -/
