Unfinished files moved out of every build target (no lake library globs `wip`). Each path mirrors its intended
location in the tree. `Tests/Ix/KeyParity.lean` here is the unbuilt edited version of the tracked file (outer key
parity subcommands); the tracked file is unchanged. See /home/sam/repos/handoff-2026-12-03/ix-aiur-formalisation.md.

`IxCCAiur/Compression/Refine/` here holds fifteen files of `b1ff10966f` that were left inside the
`IxCCAiurRefine` glob and did not build (so `lake -d IxCCAiur build IxCCAiurRefine` could not
pass), with the files that import them: `StarkVerifier/{BoundsRowSpec, BoundsBudgetRows,
BoundsRowBudget, VsKey}`, `Aggr/{Shapes, Dyn, Entry, Final, ShapesHashes, ShapesTree,
ShapesAxioms, Weak}`, `Range/ParseRange`, `Pcs/{OpenBucket, OpenBatch}`. They are unchanged.
