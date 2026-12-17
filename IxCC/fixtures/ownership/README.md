# The ownership and usage-annotation suite, Phase 1 part

The fixtures of MT.7 (phase 1 plan; design in the local note
`plans/fixtures/ownership-suite.md`). Each fixture is a Lean program written
with ix's scoped `@[...]` mode syntax (`@[erased]`, `@[once]`, `@[unique]`,
`@[borrowed]`, `let @[borrow]`), paired with its plain twin. `lake exe tests-own`
runs them.

In Phase 1 the compiler carries written contracts but never reads them
(they are "recorded but unused" in the immortal fragment), so the suite
shows what Phase 1 can show:
- **equivalence**: an annotated program ix accepts behaves like its plain
  twin at every level and natively, and compiles to the same Fir, Cfg and
  object;
- **erasure**: `0` binders, proof arguments, `Subtype` and `Decidable` cost
  nothing in the emitted code;
- **verdicts**: ix's acceptance or rejection of each annotated source, with
  the stage and code (CI never runs ix: the verdicts are data);
- **counters**: allocations, and the reference-counting events Phase 2
  will add, from a test-side stepper over `Cfg.step`, and the bytes the
  native code allocates.

It must not be read as showing any reference-counting, reuse or speed
benefit of an annotation: Phase 1 has none.

## Files

| File | What |
| --- | --- |
| [`corpus.json`](corpus.json) | the `ownership` family, format `ixcc/corpus/1` ([`docs/corpus.md`](../../docs/corpus.md)): every closure, with its source, licence, roots, cases and the values Lean 4.34's interpreter printed |
| [`verdicts.json`](verdicts.json) | format `ixcc/own-verdicts/1`: ix's verdict on every annotated source, and the corpus fixture of each accepted one |
| `src/<ID>/Annotated.lean` | an annotated source (imports `Ix.Compile.SourceContract.Elab`) |
| `src/<ID>/Plain.lean` | its plain twin: the annotated text with the contract atoms, `borrow` and the elaborator import deleted; `tests-own` checks this (`IxCCTests.Own.Strip`) |
| `<ID>-annotated.*`, `<ID>-plain.*` | the frozen closures (`.ixe`), `eq_def` sidecars (`.equations.json`) and admission censuses (`.census.json`) |

All sources were written for IxCC (Apache-2.0 OR MIT); most are the
probes of the design note, renamed by fixture id.

## Fixtures compiled today

| ID | Annotated | ix | IxCC | Code against the twin |
| --- | --- | --- | --- | --- |
| OS-01 `erased-proof-arg` | `pick (@[erased] _h : True) (n : Nat)` | accepted | compiled | equal Fir, Cfg and object |
| OS-03 `erased-data` | `ignoreFirst (@[erased] _n : Nat) (m : Nat)`, called with `n` | accepted | compiled (CX-1; `relevance-C0` before) | equal |
| OS-03b `erased-data-dead-work` | OS-03 called with `cube n` | accepted | compiled; no `natMul` in the code | equal |
| OS-14 `unique-nat-match` | `pred (@[unique] n : Nat)` with `match`, caller `(@[unique] n)` | accepted | refused, `cert: assert.contract.written` (the exported caller's parameter is not unique) | – |
| OS-22 `local-forward` | `localId (@[borrowed] x : Nat) : @[borrowed] Nat`, caller `(@[borrowed] n)` | accepted | refused, `cert: assert.contract.written` (the exported caller passes an owned argument in a tail call) | – |
| OS-02 `subtype-decidable` | plain only | – | compiled; no allocation | – |
| OS-16 `k0-reverse-plain` | plain only (its annotated twin OS-15 is rejected) | – | compiled; `2n` cells, `48n` bytes natively | – |

"Equal" is up to the source constants' numbering (ingress's indices) and
the root's content address in the object's provenance note: contracts are
part of a constant's address, so that note differs and nothing else does.

In Ixon v5 (`IxCK.Resource.check`), 5 paired twins (`OS01`, `OS03`, `OS03b`,
`OS14`, `OS22`) plus 2 plain-only fixtures (`OS02`, `OS16`) are frozen in
`corpus.json`, all compiled except the annotated `OS14` and `OS22`, whose
expected decline the manifest records; 16 additional probe-only annotated sources are accepted by v5
mode checking (`verdicts.json` `"ok"` without corpus fixtures), 23 are rejected
(including `OS-13`, which v5 Repair S refuses with `onceReentry`), and 2
(`OS-08`, `OS-36`) decline at the class oracle's depth limit (`resource-decline`,
`oracleDepthLimit`). OS-30 to OS-33, OS-38 and OS-39 have no source yet
(Phase 2 and later).

## The producer, and rebuilding

The closures and the verdicts come from the ix of this repository (role-bound;
[`docs/corpus.md`](../../docs/corpus.md), "Refreezing"), with the manifest's
anonymous command (`ix compile --no-build --consts ROOTS --equations --anon`).
ix elaborates an annotated source against the Lean libraries `lake env
printenv LEAN_PATH` names, through a `lake` stand-in (`FAKE`) that answers with
the root workspace's libraries.

```sh
# closures, sidecars, censuses and the interpreter's values; Lean
# interprets an annotated source with ix's libraries on LEAN_PATH
LEAN_PATH=$($FAKE/lake env printenv LEAN_PATH) \
  lake exe corpus rebuild fixtures/ownership/corpus.json --ix $IX --ix-path $FAKE
# the verdicts
lake exe tests-own verdicts --ix $IX --ix-path $FAKE
```

The refreeze to Ixon v4 (2026-10-03, [`docs/corpus.md`](../../docs/corpus.md))
changed every closure and no case or value, and three verdicts' first
reported failure (all still rejected; admission reports the first failing
constant in address order, and the addresses moved): N-02 `Nonduplicable` →
`UnrestrictedEscape(2)`, OS-15 `Nonduplicable` → `Unsupported("projection has
no checked field rule")`, OS-15b `Unsupported(…)` → `Nonduplicable`.

The role-bound refreeze (2026-11-11, by the ix of this repository) changed
every closure and no case or value, and six verdicts' codes: ix's resource
admission changed since the records were made (it is now ix's Lean
admission), and the same codes come out with or without the role binding.
Every verdict is still a rejection at the same stage:

| Entry | Before (code, constant) | After |
| --- | --- | --- |
| OS-04 | `Unsupported("projection has no checked field rule")`, `d73587dc77c6` | `Unsupported("external resource interface is absent from the bound profile")`, `39e06a21cf1a` |
| OS-07 | `Unsupported("projection has no checked field rule")`, `6a961b4961fa` | `Usage(1, Erased, Many)`, `46aa4f7ac46f` |
| OS-15 | `Unsupported("projection has no checked field rule")`, `c409c15276b3` | `Nonduplicable`, `912a0a741143` |
| OS-15b | `Nonduplicable`, `8628dba7ae07` | `Unsupported("external resource interface is absent from the bound profile")`, `3f8cc53b1e43` |
| OS-35 | `Unsupported("projection has no checked field rule")`, `a47e889f32d7` | `Unsupported("external resource interface is absent from the bound profile")`, `177473b099d3` |
| OS-37 | `Unsupported("projection has no checked field rule")`, `8202a0708a37` | `Nonduplicable`, `27a443fc4bbd` |

`corpus check` of this family needs no ix; `corpus check --interpret` needs the `LEAN_PATH` above.

## Running

```sh
lake exe tests-own [--native] [--only strip|fixtures|equiv|erasure|counters|cx1]
```

The family is not among `tests-corpus`'s registered families: `tests-own`
runs its roots through the same levels (and `corpus check` on its
manifest) itself.
