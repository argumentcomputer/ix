# Full-range `UInt64` on the reference-counted route

Fixtures of lane L5's raw-word steps ([design](../../../docs/raw-words-design.md)), as a family of
the [fixture corpora](../../../docs/corpus.md). Each holds `UInt64` values at or above `2⁶³`,
which have no tagged word: on the immortal route they fail with `natOverflow` (status 3, allowed
in [`corpus.json`](corpus.json)); on the reference-counted route they are raw 64-bit words
(`Cfg.Rc.Raw`) and every case gives Lean's value.

| Closure | Source | Roots | Contents |
| --- | --- | ---: | --- |
| `vs0r` | [`src/Vs0r.lean`](src/Vs0r.lean) | 1 | step S1: `UInt64` results with their top bit set returned through a non-tail recursive call (`iter`) and from a tail-recursive loop (`twist`), `UInt64` parameters across calls |
| `s2list` | [`src/S2List.lean`](src/S2List.lean) | 1 | step S2: a function that allocates a list cell per iteration (`build`) while it carries a `UInt64` with its top bit set in raw registers across each allocation |

**Not a registered family.** It is not in `Corpus.families`, so `corpus check` (without a
manifest) and `tests-corpus` do not read it, and the grounding suites' family lists do not name
it. The required gate that reads it is `tests-pipeline-rc` (`levels` compiles each fixture under
`--rc on` and `--rc auto` and checks its raw layout; `native` also runs every case natively,
`IxCCTests/Pipeline/Rc/RawWords.lean`). `corpus check fixtures/corpus/rc-words/corpus.json`
checks the frozen files; `corpus rebuild` regenerates them.

Licence: Apache-2.0 OR MIT (original programs).
