# The Lean-source annotation suite

Each fixture is a Lean program written with ix's scoped annotation syntax
(`import Ix.Compile.SourceContract.Elab`, `open scoped Ix.Modes`): the
definition assertions `@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]`, `@[in_place]` and `@[unboxed]`, binder
and result modes (`(@[unique] s : State)`, `: @[unique] State`) and field modes
(`@[shared] item : State`). `ix compile` writes them into the hashed Ixon
records; `ixcc` reads them back from the authenticated bytes and enforces them.
These fixtures are the only IxCC tests that take an annotation from Lean source
to an `ixcc` verdict; the checker unit tests elsewhere inject `DefAsserts` or
build `Fir` programs by hand.

## Files

| File | What |
| --- | --- |
| [`verdicts.json`](verdicts.json) | format `ixcc/annot-verdicts/1`: per source, its roots, its frozen fixture, the verdict that should hold (`expect`), and `known_failure` where today's behaviour differs |
| `src/<ID>/Source.lean` | the annotated source |
| `<ID>.ixe`, `<ID>.equations.json` | the frozen named closure and its `ix/compile-equations/2` sidecar |

## Cases

| ID | Source | Expect |
| --- | --- | --- |
| A-NR1 | `@[no_rc] step (@[unique] s) (@[unique] m) : @[unique] State`, `@[no_rc] loop`, `@[no_rc] runLoop` | accepted |
| A-NR2 | `@[no_rc] loop` that conses its unannotated `State` argument onto an accumulator on every iteration (the list shares it) | `assert.no_rc`: `loop` reaches the count increment procedure (the raw gate names the function by id) |
| A-NA1 | `@[no_alloc] gcdFuel` on `UInt64` | accepted |
| A-NA2 | `@[no_alloc]` on A-NR1's `step` (it builds a `State`) | `assert.no_alloc`: `step` reaches the count release wrapper (the raw gate names the function by id) |
| A-BS1 | `@[bounded_stack] gcdFuel` (tail recursive) | accepted |
| A-BS2 | `@[bounded_stack] fib` (non-tail recursive) | `assert.bounded_stack`: a non-tail call cycle (the message names the function by id) |
| A-W1 | `bump (@[unique] s) : @[unique] State` called on a fresh `State` | accepted |
| A-W2 | OS-14: the exported root's own parameter is `@[unique]` | `assert.contract.written` |
| A-WR1 | recursive `accum (k) (@[unique] s)` compiled through its equation body, called on a fresh `State` | accepted |
| A-WR2 | the same `accum` as the root | `assert.contract.written` naming `accum` (the mode survives the equation body) |
| A-SH0 | `@[no_rc] bumpCell (@[unique] c : Cell)` with an unmarked field | accepted |
| A-SH1 | A-SH0 with the field `@[shared]` | `assert.no_rc`; known failure: field modes are not ingested |
| A-SC1 | `@[unique]` on a binder of a `where` helper | accepted; known failure: ix does not parse the mode |
| A-SC2 | `@[unique]` on a root-namespace `def insert` (shares its name with `Insert.insert`) | accepted |
| A-IN1 | `@[no_rc] loop` called from the unasserted `a` and `b` (root `entry`); the copy gate keeps it out of them | `assert.no_rc` naming `loop` (checked in its own body: it incs the fields of its unannotated `State`); known failure: refused `assert.erased`, a `FirOpt` stub of `loop` counts as erasure (admitting it needs a `FirOpt` provenance theorem, unproved) |
| A-IN2 | `@[no_rc] bump` applied through a closure from `a` and directly from `b` (root `entry`) | accepted: `bump` is copied into neither the dispatcher nor `b` and passes in its own body; known failure: refused `assert.erased`, as A-IN1 |
| A-IN3 | `@[no_rc] mix` called at two sites of the unasserted root `entry` (an inliner could copy one site and keep the other) | accepted: the copy gate inlines neither, `mix` is checked in its own body |
| A-NR3 | the earlier A-NR2: `@[no_rc] loop` with an unannotated `step`, inlined into `@[no_rc] runLoop` | accepted; known failure: `runLoop` decs its Nat parameter (Nat parameters stay tagged; immediate-parameter signatures are designed on another lane) |
| A-ER1 | `@[no_rc] helper` called only from a branch the middle end removes | `assert.erased` naming `helper` |
| A-NR4 | `@[no_rc] gcdFuel` on `UInt64` | accepted |
| A-GCD0 | A-NA1, A-BS1 and A-NR4's source with no annotation | accepted |
| A-IN3P | A-IN3's source with no annotation | accepted |
| A-IP1 | `@[in_place] fill`: a loop of `set!` on an `Array UInt64` its caller passes fresh | accepted |
| A-IP1P | A-IP1's source with no annotation | accepted |
| A-IP1U | A-IP1 with `@[unique]` on `fill`'s array parameter and result | accepted; known failure: ix's mode check reads `Array.set!`'s result as shared |
| A-IP2a | A-IP1's `fill`, the caller reading the array after the call | accepted: the contract covers `fill`'s reach; the caller passes a unique array (it copies the shared one) |
| A-IP2b | A-IP2a with the aliasing caller `both` also `@[in_place]` | `assert.in_place` naming `both`: the copy is in its reach |
| A-IP3 | `@[in_place] grow`: a loop of `push` | `assert.in_place` naming `grow`: growth |
| A-UB1 | `@[unboxed] mix` on `UInt64` over a packed `Array UInt64` | accepted |
| A-UB1P | A-UB1's source with no annotation | accepted |
| A-UB2 | A-UB1 over `Nat` and `Array Nat` | `assert.unboxed` naming `mix` |
| A-UB3 | `@[unboxed] mixW` on `UInt64`, no array | accepted: word arithmetic in raw registers, no `natOverflow` exit on the raw program (tagged `Nat` arithmetic is refused: `PerfContractTests` section 6) |

## Object comparisons

An entry's `objects` lists twins whose executables, written by `ixcc` with `--no-embed-cert`
(the bare executable, without the certificate trailer) and the listed `flags`, must be
byte-identical outside the provenance note's root address (`same`) or differ there (`differs`). The
root is the address of the closure's root record, into which annotations are hashed. `@[no_rc]`, `@[no_alloc]` and `@[bounded_stack]`
are checks: A-NR4, A-NA1 and A-BS1 must each give the same executable as the unannotated A-GCD0,
and so is `@[in_place]`: A-IP1 must give the same executable as A-IP1P. A-UB1 must differ from
A-UB1P: the copy gate keeps the asserted, non-recursive `mix` out of `entry`, which A-UB1P inlines.
An assertion also changes what the inliner may copy (the copy gate keeps an asserted callee out of
an unasserted caller), so A-IN3 must differ from A-IN3P, with and without `--opt`.

## Running and refreezing

```sh
lake build ixcc tests-annot
lake exe tests-annot                    # ixcc on every frozen fixture
lake exe tests-annot freeze --ix IX     # re-run the producer (ix of this repository)
```

`freeze` copies each source into a scratch directory and runs `IX compile` from
the repository root, so the root workspace's libraries provide
`Ix.Compile.SourceContract.Elab`. CI never runs ix: the frozen closures are data.

Frozen with the `ix` of this tree (`sb/ixcc-annot`, 2026-12-09) built with
`IX_NATIVE_EXECUTORS=0 lake build ix`: the IxCCAiur drift from `CodeOk.caseNatBound` stops the
default configuration at `formal_generated`. `ix compile`'s output does not depend on that
setting: `IX_NATIVE_EXECUTORS` only enables the Rust feature `native-executors`
(`crates/ffi/Cargo.toml`), that is, `ix-prover/native`, which swaps the prover's interpreter for
the generated executors (`crates/ix-prover/src/executor.rs`), and `ix compile` runs no prover.
Checked by bytes: `benchmarks/fixtures/reverse/Reverse.lean` frozen with this binary and with the
2026-12-05 binary of `ix.sb-ixcc-merge` (built before the drift, so without `IX_NATIVE_EXECUTORS=0` unless its builder set it) gives the same `.ixe` (sha256
`bf0a03ea…1c5c`) and the same equations sidecar (`167e7e0e…e3f8`).
