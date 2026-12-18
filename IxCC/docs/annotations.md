# Source annotations: evidence per annotation

The bar every annotation has to meet for 0.5:

1. tests of its behaviour written in Lean source and compiled by `ix compile`;
2. a checker whose proved theorem establishes its stated condition on the checked intermediate
   representation, not a convention (the runtime effect on the emitted binary is not proved; see
   "Current proof scope" below);
3. it solves a real performance problem against other compilers, or is a clean improvement;
4. it is benchmarked.

An annotation that cannot meet the bar is removed from the surface rather than
shipped half-working. In the table, every "none" and "not measured" is a gap to
close or a reason to remove the annotation.

**Current proof scope.** Usage annotations cannot change program results: `Ixon.DefAsserts`
(`@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]`, `@[in_place]`, `@[unboxed]`) are checks, not
semantic transformations, and their only codegen effect is gating which proved-correct copy
rewrites fire (`Own.Plain.SmallInline.run_refines` and `Own.Plain.UnboxReturn.unboxReturn_sound`
are quantified over every `Own.Plain.CopyGate.Gate`). Every `verify-exe` route (immortal, zero-RC
and plain-RC, unoptimized and optimized, including standard-input executables, plus Mode `0x03`
counted-cells) re-checks them after replay against the program the verifier replayed. However, the
checker soundness theorems in the table establish syntactic or structural conditions on
intermediate representations—on the plain-RC route, the pre-optimization raw program
`Cfg.Rc.ArrayNative.rawProgram` before `ArrayInline` and `Lir.Opt` (and `Own.Plain.evalCall` for
`checkSemanticNoRcGate_eval_export_refines_reclaims`); on zero-RC and immortal routes, Cfg/Lir
reachability predicates; for `@[bounded_stack]`, Lir `CallPath` bounds over checked `FrameLayout`
sizes—not the runtime or performance effect on the emitted executable. Later passes are covered by
behaviour-preservation theorems, which preserve results rather than allocation, RC traffic, copies
or frame size; no capstone consumes the checker soundness lemmas (`Exe/Cert/Proof.lean` and
`IxCCCorrect/VerifySoundShipped.lean` only expose that the assertion check returned ok). In
addition, nothing in the pipeline emits a cell reuse yet (`Rt/Rc/Gen/Proof/InPlace.lean`), so
`@[in_place]` currently checks the absence of copies and allocation rather than that reuse occurs.
No theorem yet says the emitted executable performs no allocation, no RC operation or no copy.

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
code came from (`checkFirInline`'s docstring lists what a count cannot see). A function of an
asserted constant that `FirOpt` leaves as a `.trap` stub counts as erasure (`assert.erased`), even
when the constant's code lives on in a worker of its own: admitting such a stub needs a provenance
theorem about `FirOpt` that is not proved (A-IN1 and A-IN2 are known failures for this). A compile whose closure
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
| `@[no_rc]` | `@[no_rc] def f …` | assertion | `Recheck.DefAsserts.checkFunAsserts`: `checkNoRc`, or `checkSemanticNoRcGate` with a plain-RC ownership witness; `checkNoRc_sound`, `checkSemanticNoRcGate_sound` (`Recheck/DefAsserts.lean`), `Recheck/Proof/DefAssertsNoRc.lean`; part of `KernelAccepted.defAsserts` | A-NR1: **known failure**, ix's mode check (IxCK.Resource reading) refuses `loop` read from `loop.eq_def` through the run table (`revokedUse … at a unique position: a call`); `step`'s two-discriminant matcher reads as a matcher tree | A-NR2: passes: `assert.no_rc`, the raw gate refusing `loop`'s function for the count increment procedure it reaches (the message names the function by id) | reference-count traffic in state-machine loops that Rust and Koka/FBIP code does not pay (`msg-loop`) | `msg-loop-annot` (source and runner wiring exist): not measured |
| `@[no_alloc]` | `@[no_alloc] def f …` | assertion | `checkFunAsserts`: `checkNoAlloc`; `checkNoAlloc_sound` | A-NA1: passes (grounded; 1 assertion checked) | A-NA2: passes: `assert.no_alloc`, the raw gate refusing `step`'s function for the count release wrapper it reaches (the message names the function by id; `step`'s two-discriminant matcher reads as a matcher tree, `IxCK.Resource.matchTree`) | allocation in inner loops of word-arithmetic kernels (C/Rust peers allocate nothing there) | none named; not measured |
| `@[bounded_stack]` | `@[bounded_stack] def f …` | assertion | `checkFunAsserts`: `StackWitness`; `stackWitness_depth_bound`, `stackWitness_no_nontail_cycle` | A-BS1: passes (grounded; 1 assertion checked) | A-BS2: passes: `assert.bounded_stack`, a non-tail call cycle (the message names the function by id) | none: a safety property (no stack overflow), not a speed one; candidate for "clean improvement" | not applicable; not measured |
| parameter `@[unique]` | `(@[unique] x : T)` | assertion (lower bound on the verified signature) | `Own.Plain.writtenHonouredE` inside `DefAsserts.check` and the RC replays; `RcReplay.sound` with `writtenHonoured` | A-W1: passes; A-WR1: passes; A-SC2: **known failure**, ixcc refuses a fresh argument to `insert` on a one-field State (`assert.contract.written`); A-SC1: **known failure**, ix does not parse a mode on a `where` helper | A-W2: passes (`assert.contract.written` naming the parameter); A-WR2: passes (`assert.contract.written` naming `accum`'s result); ownership OS-14 | in-place reuse of unique cells (Koka FBIP; `rbmap_fbip`, `reverse`) | `rbmap_fbip-annot`, `reverse-annot` (source and runner wiring exist): not measured |
| parameter `@[borrowed]` | `(@[borrowed] x : T)` | assertion | `writtenHonouredE`, as above | ownership OS-22's callee (accepted by ix) | ownership OS-22 (`assert.contract.written`) | avoided inc/dec on read-only arguments (Lean's own `@&`) | not measured |
| result `@[unique]` | `… : @[unique] T` | assertion | `writtenFunHonouredE` | A-NR1, A-W1 | none | as parameter `@[unique]` | not measured |
| result `@[borrowed]` | `… : @[borrowed] T` | none (read by nothing in IxCC) | none | none | none | none | removal candidate |
| `let @[borrow]` / `let @[unique]` | `let @[borrow] y := x` | none: selects the zero-RC policy (`zeroRcLet`) and nothing else | none | none | none | none until O1 maps it to `pbrw` | removal candidate until O1 |
| `@[once]`, `@[erased]` | `(@[once] x : T)`, `(@[erased] h : P)` | assertion (ingress resource check; erasure) | `IxCK.Resource.check`, `IxCK.Resource.Proof.checkSound`; relevance | ownership OS-01, OS-03 (`@[erased]`) | ownership verdicts (ix refusals) | `@[erased]`: proof and index arguments cost nothing at run time | erasure shown in the ownership suite; not benchmarked |
| field `@[shared]` | `@[shared] item : T` in a structure | none: written into the record, checked by ix's N5, dropped before IxCC (`Fir/Syntax.lean:59`, `Fir/Rep.lean:51`) | none | A-SH0: **known failure**, ixcc refuses the valid program (`assert.no_rc`: dynamic inc of a field read from the unique cell) | A-SH1: **known failure**, refused with A-SH0's message, so the field mode has no effect | none until field modes are ingested (onechecker C2) | not measured |
| `@[in_place]` | `@[in_place] def f …` | assertion | `checkFunAsserts`: `Own.Plain.InPlace.checkInPlaceLir` on the raw program of the plain-RC lowering (`Cfg.Rc.RawGate.allow … .inPlace`; every reachable source function asserted `@[in_place]`; `checkInPlaceProgramE`); `checkInPlace_sound` (`Own/Plain/Proof/InPlace.lean`) | A-IP1: accepted, the same executable as its unannotated twin A-IP1P; A-IP2a: accepted; A-IP1U: **known failure**, ix's mode check reads `Array.set!`'s result as shared | A-IP2b: `assert.in_place` naming `both` (a copy in its reach); A-IP3: `assert.in_place` naming `grow` (growth) | in-place update of unique trees (`rbmap_fbip` vs Koka) | `fixtures/annotations/bench/IP1Fill.lean`, `IP1Alias.lean` (sources only): not measured |
| `@[unboxed]` | `@[unboxed] def f …` | assertion | `checkFunAsserts`: `Recheck.UnboxedCheck.checkUnboxed` on the raw program of the plain-RC lowering (`Cfg.Rc.RawGate.allow … .unboxed`; no `natOverflow` exit; `funUnboxedFir` on every reachable source function); `checkUnboxed_sound` (`Recheck/Proof/UnboxedCheck.lean`) | A-UB1: accepted (its executable differs from the unannotated A-UB1P: the copy gate keeps `mix` out of `entry`); A-UB3: accepted (`mixW`: word arithmetic in raw registers) | A-UB2: `assert.unboxed` naming `mix` (`Nat`); tagged `Nat` addition refused for its `natOverflow` exit (`IxCCTests/Recheck/PerfContractTests.lean` section 6, in memory) | boxed scalars in word-arithmetic code | none; not measured |
| `@[inline]`, `@[specialize]`, `@[noinline]` (Lean's) | Lean attributes | would be producer hints | not transported; the inline and specialise certificates are checked whatever chose them | none | none | none measured | not measured |
