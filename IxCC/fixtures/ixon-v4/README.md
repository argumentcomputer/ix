# Frozen ix frontend fixtures

The vectors (`claims.tsv`, `expressions.txt`, `reject-parity.txt`, `text.tsv`) and
the primitive inventory `primitives.tsv` are unchanged copies of the root
package's `Tests/Fixtures/ixon/` in this repository, copied by `lake exe refreeze-ixon package --ix-repo ..
--ix-revision HEAD`. The retired v4 resource handoff fixtures (`handoff/`,
`resource.tsv`) were deleted ahead of the Ixon v5 migration.
`README.md` and the copied license notices are IxCC packaging additions. Do not
regenerate expected bytes from the consumer codec.

Run `lake exe tests-ixon-v3` from `IxCC/`. See
[`docs/ixon-v4.md`](../../docs/ixon-v4.md) for admitted behavior and budgets.

## K1 pack

[`k1/`](k1/README.md) holds the first-rung scalar programs of the x86 plan, compiled
from ordinary Lean with `ix compile --equations`. The closure includes the
realized unfolding theorem (`f.eq_def`) of every recursive definition it
reaches, and `equations.json` names each definition/theorem pair by address.
The [manifest](k1/corpus.json) records the original producer version,
commands, root addresses and file hashes.

## Role-bound closures

The `.ixe` closures under `IxCC/fixtures` use envelope `0xE5` and role
specification version 5. The directory name is historical. The producer
versions in the manifests describe the frozen declarations. The role
binding is a separate commitment from the constant root.

For a binding-only update from version 4, authenticate the old binding
and decode its canonical table. Retain all bound roles and evidence. For
the Lean 4.34.1 closures, append the default wrapper addresses actually
present in the constant table in role order. `outParam` and `semiOutParam`
share one entry. `optParam` and `autoParam` have their own entries. Check
the new table and use `RoleTable.toBytes` and `Ixon.Env.putBindingHeader`
to encode it with its BLAKE3 address. The bytes before and after that header
must match the original. Reproduce each named twin with the same selection
of unfolding equations and verify its original SHA-256 with the old binding
before recording the new digest.

The `phase1-decline/strings` fixture predates the extra unfolding equations
for string operations. Its named twin uses the original equation selection
without the additional `String.length` theorems. Its declaration set,
including its root, must stay identical to the anonymous fixture.

## Src tables and diagnostics

`src-tables.tsv` holds the Src front end's pinned `lazy` rows (the 28
`@[macro_inline]` Init declarations, `Bool.or` and `Bool.and`, with their
by-name arities) and its opaque-by-value row (`Lean.opaqueId`), transcribed
in `IxCC.Src.Pinned` (`pin-src-tables --repin` after a refreeze). `src-names.tsv` resolves a few Init names for
tests only; it is an untrusted oracle. [`src-diag/`](src-diag/README.md) is
the admission-diagnostics closure, [`src-sortpoly/`](src-sortpoly/README.md)
the sort-polymorphism closure (level-exact relevance), and
[`erased-blocks/`](erased-blocks/README.md) mutual and nested inductive blocks for the relevance
check's tests of constructor fields written erased. All five come from
`lake exe pin-src-tables` (`IxCCTests/Scripts/PinSrcTables.lean`) with the same ix
producer as the K1 packs; `src-tables.provenance.json` and each directory's
`provenance.json` record it, and `tests-src` compares the TSVs with the Lean
tables.
