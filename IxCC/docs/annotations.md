# Source annotations: evidence per annotation

The bar every annotation has to meet for 0.5:

1. tests of its behaviour written in Lean source and compiled by `ix compile`;
2. a checker with a proved theorem that covers its effect, not a convention;
3. it solves a real performance problem against other compilers, or is a clean improvement;
4. it is benchmarked.

An annotation that cannot meet the bar is removed from the surface rather than
shipped half-working. In the table, every "none" and "not measured" is a gap to
close or a reason to remove the annotation.

Lean-source tests are the suite in
[`fixtures/annotations`](../fixtures/annotations/README.md) (`lake exe tests-annot`)
and the ownership suite in [`fixtures/ownership`](../fixtures/ownership/README.md).
Claim coverage: an assertion is checked on the functions of the compiled
program, that is, the target's reachable closure. Assertions on constants that
are in the `.ixe` but have no compiled function in that reach (never reached, or
inlined into a caller) are not checked by the per-function checkers and are not part of
the claim. Inlining an asserted constant into a caller whose assertions do not subsume it is
refused (`assert.inline`): in the middle end each inlining step is checked
(`checkMidNoUnsafeInline`). The FIR optimiser `FirOpt` gates its two passes that copy a
function's body into callers (`SmallInline`, `UnboxReturn`; `Own.Plain.CopyGate`, fed the
assertions the kernel reading decodes through `Config.copyGate`): asserted code is copied only
into callers whose assertions subsume it. Without trusting the gate, `checkFirInline` refuses a
program in which a function that called the constant before `FirOpt` (or, when that function
became a stub, a caller in its place) has fewer direct call sites into the constant's functions
after it than before, or none. Not proved: that check counts call sites, it does not track where
code came from (`checkFirInline`'s docstring lists what a count cannot see). A compile whose closure
carries assertions prints the count, and names the constants it does not claim:
`assertions: N checked on constants the target reaches[; M not claimed, no
compiled function in the target's reach: Name (#address), …]`.

Lean-source fixtures frozen with the `ix` of this tree (`sb/ixcc-annot`, 2026-12-09) built with
`IX_NATIVE_EXECUTORS=0 lake build ix`: the IxCCAiur drift from `CodeOk.caseNatBound` stops the
default configuration at `formal_generated`. `ix compile`'s output does not depend on that
setting: `IX_NATIVE_EXECUTORS` only enables the Rust feature `native-executors`
(`crates/ffi/Cargo.toml`), that is, `ix-prover/native`, which swaps the prover's interpreter for
the generated executors (`crates/ix-prover/src/executor.rs`), and `ix compile` runs no prover.
Checked by bytes: `benchmarks/fixtures/reverse/Reverse.lean` frozen with this binary and with the
2026-12-05 binary of `ix.sb-ixcc-merge` (built before the drift, so without `IX_NATIVE_EXECUTORS=0` unless its builder set it) gives the same `.ixe` (sha256
`bf0a03ea…1c5c`) and the same equations sidecar (`167e7e0e…e3f8`).

Annotated benchmark variants (`benchmarks/fixtures/<plain>-annot`, listed in
`benchmarks/comparisons/annotated-fixtures.json`, run with the peers runner's
`--suite annotated`, which puts each beside its plain fixture): `msg-loop-annot`,
`rbmap_fbip-annot`, `reverse-annot`. Not measured yet.

| Annotation | Syntax | Kind | Checker; theorem | Accepted Lean-source test | Refusal Lean-source test | Performance problem it addresses (peer, benchmark) | Benchmark fixture; measured effect |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `@[no_rc]` | `@[no_rc] def f …` | assertion | `Recheck.DefAsserts.checkFunAsserts`: `checkNoRc`, or `checkSemanticNoRcGate` with a plain-RC ownership witness; `checkNoRc_sound`, `checkSemanticNoRcGate_sound` (`Recheck/DefAsserts.lean`), `Recheck/Proof/DefAssertsNoRc.lean`; part of `KernelAccepted.defAsserts` | A-NR1: **known failure**, ix's mode check (IxCK.Resource reading) refuses: `revokedUse … returned unique` from `step`'s two-discriminant matcher; the front-end refusal for recursive definitions is fixed | A-NR2: passes: `assert.no_rc` naming `loop` (its specialised copy is the function checked; the unspecialised original, unreachable before `FirOpt`, is stubbed and no longer counts as erasure) | reference-count traffic in state-machine loops that Rust and Koka/FBIP code does not pay (`msg-loop`) | `msg-loop-annot` (source and runner wiring exist): not measured |
| `@[no_alloc]` | `@[no_alloc] def f …` | assertion | `checkFunAsserts`: `checkNoAlloc`; `checkNoAlloc_sound` | A-NA1: passes (grounded; 1 assertion checked) | A-NA2: **known failure**, ix's mode check refuses `step` (`revokedUse`); not about `@[no_alloc]`: a two-discriminant `match` over `@[unique]` values is not a case shape in IxCK.Resource | allocation in inner loops of word-arithmetic kernels (C/Rust peers allocate nothing there) | none named; not measured |
| `@[bounded_stack]` | `@[bounded_stack] def f …` | assertion | `checkFunAsserts`: `StackWitness`; `stackWitness_depth_bound`, `stackWitness_no_nontail_cycle` | A-BS1: passes (grounded; 1 assertion checked) | A-BS2: **known failure**, refused as `assert.erased` (the non-tail recursive `fib` never reaches Cfg; the stack check is not evaluated) | none: a safety property (no stack overflow), not a speed one; candidate for "clean improvement" | not applicable; not measured |
| parameter `@[unique]` | `(@[unique] x : T)` | assertion (lower bound on the verified signature) | `Own.Plain.writtenHonouredE` inside `DefAsserts.check` and the RC replays; `RcReplay.sound` with `writtenHonoured` | A-W1: passes; A-WR1: **known failure**, ix's mode check refuses `accum` read from `accum.eq_def` (`revokedUse: a binding is read, after a unique transfer`); A-SC2: **known failure**, ixcc refuses a fresh argument to `insert` on a one-field State (`assert.contract.written`); A-SC1: **known failure**, ix does not parse a mode on a `where` helper | A-W2: passes (`assert.contract.written` naming the parameter); A-WR2: **known failure**, ix's mode check refuses the source (as A-WR1) before ixcc; ownership OS-14 | in-place reuse of unique cells (Koka FBIP; `rbmap_fbip`, `reverse`) | `rbmap_fbip-annot`, `reverse-annot` (source and runner wiring exist): not measured |
| parameter `@[borrowed]` | `(@[borrowed] x : T)` | assertion | `writtenHonouredE`, as above | ownership OS-22's callee (accepted by ix) | ownership OS-22 (`assert.contract.written`) | avoided inc/dec on read-only arguments (Lean's own `@&`) | not measured |
| result `@[unique]` | `… : @[unique] T` | assertion | `writtenFunHonouredE` | A-NR1, A-W1 | none | as parameter `@[unique]` | not measured |
| result `@[borrowed]` | `… : @[borrowed] T` | none (read by nothing in IxCC) | none | none | none | none | removal candidate |
| `let @[borrow]` / `let @[unique]` | `let @[borrow] y := x` | none: selects the zero-RC policy (`zeroRcLet`) and nothing else | none | none | none | none until O1 maps it to `pbrw` | removal candidate until O1 |
| `@[once]`, `@[erased]` | `(@[once] x : T)`, `(@[erased] h : P)` | assertion (ingress resource check; erasure) | `IxCK.Resource.check`, `IxCK.Resource.Proof.checkSound`; relevance | ownership OS-01, OS-03 (`@[erased]`) | ownership verdicts (ix refusals) | `@[erased]`: proof and index arguments cost nothing at run time | erasure shown in the ownership suite; not benchmarked |
| field `@[shared]` | `@[shared] item : T` in a structure | none: written into the record, checked by ix's N5, dropped before IxCC (`Fir/Syntax.lean:59`, `Fir/Rep.lean:51`) | none | A-SH0: **known failure**, ixcc refuses the valid program (`assert.no_rc`: dynamic inc of a field read from the unique cell) | A-SH1: **known failure**, refused with A-SH0's message, so the field mode has no effect | none until field modes are ingested (onechecker C2) | not measured |
| `@[in_place]` | none (no attribute, no record field) | intended assertion | `Own.Plain.InPlace.checkInPlaceLir`, `checkInPlace_sound` (`Own/Plain/Proof/InPlace.lean`); not called by any pipeline module | none | none | in-place update of unique trees (`rbmap_fbip` vs Koka) | not measured |
| `@[unboxed]` | none | intended assertion | `Recheck.UnboxedCheck.checkUnboxed`, `checkUnboxed_sound`; not called by any pipeline module | none | none | boxed scalars in word-arithmetic code | not measured |
| `@[inline]`, `@[specialize]`, `@[noinline]` (Lean's) | Lean attributes | would be producer hints | not transported; the inline and specialise certificates are checked whatever chose them | none | none | none measured | not measured |
