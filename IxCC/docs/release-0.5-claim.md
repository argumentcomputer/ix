# What IxCC 0.5 claims

This note states what the 0.5 compiler establishes about the files it writes. It names the
theorems and the hypotheses they take. Where this note and the help text or another document
disagree, this note governs. A property not stated here is not claimed.

All theorems named here depend only on `propext`, `Classical.choice` and `Quot.sound`. Their
`#print axioms` fences are in `IxCCCorrect/Fence.lean` and `IxCCTests/Fences/`.

## 1. The default: grounded, for one first-order root

`ixcc compile CLOSURE.ixe --root R --exe OUT --embed-cert` with no other options runs `--rc auto`,
the certified Lir optimizer (`--opt`), and certification level `grounded`. That level requires
three checks, each of which must pass:

1. **Replay.** The program is re-derived from the closure and the certificate, the optimizer
   is re-run, and the result is translation-validated. The certificate is untrusted.
2. **HOOK (a), shape.** `checkArtifactShape` (`IxCC/Exe/CertShaped.lean`).
3. **HOOK (b), grounding.** `groundShapeCheck`, `groundShapeCheckRc` or
   `groundShapeCheckRcFront` (`IxCC/Ground/Pipeline.lean`), depending on the route.

Before writing, `--embed-cert` re-verifies the bytes it is about to write with
`Exe.Cert.verifyExeBytesCertified .grounded`. `ixcc verify-exe` runs the same verifier on an
existing file.

**The theorem.** `IxCC.Correct.correctGroundedShipped_of_verifyExeBytesGrounded`
(`IxCCCorrect/VerifySoundShipped.lean`) covers standard-argument executables. The
`--stdin` variant is `correctGroundedShipped_of_verifyExeBytesGroundedBytes` in the same file,
concluding `Tier1Stdin`.

- Hypothesis: `Exe.Cert.verifyExeBytesGrounded exe extEnv? extEq? limits = .ok vg`, at any
  kernel `limits`, and the claim names a role table.
- Conclusion, for the public `Claim` built from the verified trailer:
  `LayoutIs claim exe ∧ Tier1 claim envBytes exe ∧ Tier2 claim exe`.
  These are stated in `IxCCCorrect/Tiers.lean` and speak about the shipped file `exe`
  itself, not an intermediate image.
- `Tier1` (functional correctness):
  - `Admits` holds: the committed environment bytes decode and have the claim's root and role
    table, IxCK's reader reads them at the claim's limits, the result has a model
    (`HasModel`), and the target resolves.
  - On every invocation, every loader state and every finite trace of the file, standard
    output is either empty or a prefix of the rendering of an answer. That answer `Agrees`
    with the kernel meaning of the target: in every model of the environment, over every set
    theory, the target applied to the arguments and the answer's term denote the same set
    (`SameDenotation`).
  - A trace that exits with status 0 has written the whole rendering.
  - No source evaluator (SrcEval) and no "source goes wrong" case appears in the statement.
- `Tier2` (safety), on every finite trace:
  - every system call is in the calling convention's envelope (`SysAllowed`);
  - no reachable state is one the processor model leaves unspecified (`¬ Unspecified`);
  - no byte outside the file's zero-filled segments changes (`Kept`).

**The grounded level is trap-free.** `IxCC.Correct.GroundedShipped` (`IxCCCorrect/CliCompile.lean`),
which every grounded `--embed-cert` executable meets (`Embedded.shipped_of_grounded`), also states
`NeverTraps` (`IxCCCorrect/TrapFreeB.lean`) in every set theory: the trailer carries the core the
artifact builds to, a certificate replays that artifact from the program ingested from the
claim's environment, and the artifact's first root, the claim's target, never traps at any
clock, on `Nat` literals of its arity (a plain executable) or on the `ByteArray` of any byte
string (`--stdin`). On the scalar route the shape check gives it
(`neverTraps_of_verifyExeBytesGrounded`). On the array and standard-input routes the grounding
also runs the trap-free decisions on the kernel's acceptance of the closure with the in-range
record `IxCC.Correct.arrayLtRecord` added (`neverTraps_of_verifyExeBytesGroundedAT`,
`neverTraps_of_verifyExeBytesGroundedBytes`); a root they refuse is refused by name
(`trapFree.lets`, `trapFree.arrayLt`, `trapFree.emptyRec`, `trapFree.emptyCases`, and
`trapFree.blob` for a record the kernel does not accept), naming `--shape-only`. A program that
can trap is shaped at most. There is no flag that turns the decisions off. Note that
`GroundedShipped` / `Embedded.shipped_of_grounded` cover Modes `0x01` and `0x02`; Mode `0x03`
(`--nat-cells`) has its own unconditional shipped-ELF theorems:
`IxCC.Correct.cellsGrounded_shipped_sound_unconditional` (`IxCCCorrect/CellsGroundedSound.lean`,
plain argv, scalar or array shape) and
`IxCC.Correct.correctCellsGroundedShippedStdin_unconditional`
(`IxCCCorrect/CellsGroundedBytesSound.lean`, `--stdin`). Neither takes `hscalar`, `hnoTrap`, or
`hroleSome` hypotheses: `verifyCellsExeBytesGrounded` / `verifyCellsExeBytesGroundedBytes`
refuse `claim.roleTable = none` before any banner, and the earlier trap-allowing `certOkT`
fallback and `certification: grounded, trap-allowing (...)` banner have been retired.

The verifier's own decomposition is `IxCC.Exe.Cert.verifyExeBytesGrounded_sound`
(`IxCC/Exe/CertShaped.lean`). It has four route cases:

| Route | Grounding check | Lemmas |
|---|---|---|
| zero-RC or immortal | `groundShapeCheck` after `Recheck.run` | `groundShapeCheck_sound` (`IxCCCorrect/GroundShape.lean`) |
| plain-RC | `groundShapeCheckRc` after `RcReplay.runUnified` | `groundShapeCheckRc_sound` (`IxCCCorrect/VerifySound.lean`) |
| zero-RC or immortal, `--opt` | `groundShapeCheck` on the base certificate after `OptReplay.runOpt` | `Opt.tier12_shipped` (`IxCCCorrect/OptTiers.lean`) |
| plain-RC, `--opt` | `groundShapeCheckRcFront` after `OptReplay.runOptRc` | `groundShapeCheckRcFront_sound` (`IxCCCorrect/VerifySound.lean`), `RcOpt.tier12_shipped` (`IxCCCorrect/OptTiers.lean`) |

On the `--no-opt` single-root default path, `IxCC.Correct.compileCertifiedGrounded_sound`
(`IxCCCorrect/CompileCertified.lean`) states the same `LayoutIs ∧ Tier1 ∧ Tier2` for the output of
`Compile.compileCertifiedGrounded`.

**Kernel meaning and its premise.** "Kernel meaning" means denotation in every model of the
environment IxCK's reader read (`Ix.Kernel.Model`, `Ix.Kernel.Denotes`).

- `HasModel` is discharged from IxCK's acceptance by the kernel's model-existence theorem
  (`IxCCCorrect.AdmitsKernel.admits_of_accept`).
- The quantifier ranges over set theories with the kernel's universe chain. If none exists,
  `Agrees` holds vacuously. That existence is the standing assumption of the kernel's own
  consistency theorem, and Lean cannot prove it.
- The clause is about semantic validity, not about what the kernel's reduction computes.

**What grounding covers.** Grounding covers:

- the single root of a plain (argv) or `--stdin` executable;
- `Nat` parameters;
- a result of type `Nat` or an enumeration, including `Bool` (`Ground.resTy`, `FoTy`);
- policies `immortal`, `zeroRc` and `plainRc`, with or without `--opt`;
- programs whose source uses `Array` internally (the array route below).

**The array route.** A plain executable whose program the scalar shape check refuses is checked
on the array route instead, at both `grounded` and `shaped`. At `shaped` the status line and
`verify-exe` say `trap-allowing`; at `grounded` the grounding also runs the trap-free decisions. A program the scalar shape check accepts never takes this route, and a
program the scalar grounding refuses after its shape passed stays refused.

| | Scalar route | Array route |
|---|---|---|
| Shape check | `checkArtifactShape` (`SrcShape.certOk`): `NeverWrong` | `checkArtifactShapeT` (`SrcShape.certOkT`): `NeverStuck` |
| Grounding check | `groundShapeCheck`, `groundShapeCheckRc`, `groundShapeCheckRcFront` | `trapFreeZ`, `trapFreeRcF` (`IxCC/Exe/CertTrapFree.lean`): `groundShapeCheckA`, `groundShapeCheckRcFrontA` (`IxCC/Ground/Pipeline.lean`; Route M + `Array` check) and the trap-free decisions |
| Verifier | `Exe.Cert.verifyExeBytesGrounded` | `Exe.Cert.verifyExeBytesGroundedAT` |
| Verifier decomposition | `verifyExeBytesGrounded_sound` | `verifyExeBytesGroundedT_sound`, through `verifyExeBytesGroundedAT_T` |
| File theorem | `correctGroundedShipped_of_verifyExeBytesGrounded` | `correctGroundedShippedA_of_verifyExeBytesGroundedT`, and `neverTraps_of_verifyExeBytesGroundedAT` |
| Grounding lemmas | `groundShapeCheck_sound`, ... | `groundShapeCheckSrcA_sound`, `GroundOkRAL.toS` (`IxCCCorrect/GroundArrayL.lean`) |
| Shipped tiers | `tier1Clauses_of_outcomeR`, `Opt.tier12_shipped`, `RcOpt.tier12_shipped` | `tier12_shippedTS`, `Rc.tier12_shippedTS`, `Opt.tier12_shippedTS`, `RcOpt.tier12_shippedTS` |

Both file theorems conclude the same `LayoutIs claim exe ∧ Tier1 claim envBytes exe ∧
Tier2 claim exe`. The difference is in the runs they allow:

- The array route's shape check lets the source **trap**: reach an empty recursor at a relevant major
  premise, for example an `Array` index out of bounds or `panic!`.
- The executable then reports the trap on standard error and exits with a nonzero status
  (`PlainExeOutcomeT` = `PlainExeOutcome ∨ TrapReported`).
- Such a run prints nothing beyond a prefix of a rendered answer and never exits 0, so it is one
  of the failing runs `Tier1` already leaves unconstrained (§3). `Tier2` holds on it too.
- A grounded executable never traps (`NeverTraps`, above): on the array and standard-input
  routes the trap-free decisions exclude these runs. A shaped array-route executable may trap,
  and so may a shaped standard-input executable (`--stdin`): its shape check is the
  trap-allowing `certOkT`, and `compile` labels it `trap-allowing`. A trap is never printed as
  an answer.

`Compile.compileCertifiedGrounded_sound` does not cover the array route; on it, only the
`--embed-cert` / `verify-exe` file theorem applies.

### Roots with word parameters (object interface)

For a root whose parameters are `Nat`s or fixed-width words (`UInt8`/`UInt16`/`UInt32`/`UInt64`),
the theorems `IxCC.Correct.checkGroundReplayExtW_direct` (`IxCCCorrect/GroundExtDirectW.lean`,
`--no-opt`) and `IxCC.Correct.checkArtifactGroundedExtW_rc_direct` /
`checkArtifactGroundedExtW_rcOpt_direct` (`IxCCCorrect/GroundExtDirectArtW.lean`, `--opt` and
`--equations`) cover object output with a plain-RC data result. When their checks accept,
`compile` prints `certification: grounded, data result, word arguments zero-extended to 64 bits
(…)`. A root with a 64-bit word among its parameters or in its declared result is refused by name
(`word.w64-root`) at every level and never built: a word crosses the root boundary as a tagged
immediate below `2^63`, so such a root would answer only part of its domain. Apart from that
refusal the word-parameter route only upgrades: at the grounded level it replaces a refusal of
the `Nat` routes when it accepts, and when it refuses too the `Nat` routes' refusal stands, the
word route's reason appended (`Cli.wordRouteDecision`).

The theorems' conclusion is the one of
`checkGroundReplayExt_direct`, with the kernel application built per parameter: the literal `m`
for a `Nat`, `UIntN.ofNat m` for a word.

The certified deliverable is the executable (`--exe`, IxCC's own verified link). Objects are an
internal and benchmark format; the only foreign linker of IxCC objects is the benchmark runner,
whose entry (`benchmarks/runner/entry/row_ixcc.c`) declares every argument `uint64_t`.
`--exe` refuses a root with word parameters today (`exe.params`: the entry passes decimal
natural numbers to `Nat` parameters only), so no executable-level claim covers word parameters
yet. The object interface this claim is about:

- IxCC's exported root takes every argument as a full 64-bit value, one per parameter, in the
  SysV argument registers.
- A word parameter of width `w` must hold a value below `2^w` as that whole 64-bit value
  (hypothesis `ArgsFitW`). On any other input nothing is claimed: at the source a word primitive
  on a number at or above `2^w` is stuck, and a stuck source constrains nothing.
- Callers in C or Rust must declare such parameters as 64-bit (`uint64_t` / `u64`), not as the
  narrow C type. Under the SysV x86-64 convention the bits above a narrow argument are
  unspecified: above 32 bits for `uint32_t`, above the width for `uint8_t`/`uint16_t`. So a
  caller declaring the narrow type can pass an out-of-range value without knowing it, and that
  input is outside the claim.
- Neither `compile --signatures` nor any other output gives the per-parameter widths or a C
  header. `--signatures` lists each root's name, symbol, parameter count and readback type, so
  the 64-bit declaration is the caller's responsibility.

Not covered, and refused as such at the default level:

- The trap-allowing (array) data-result route grounds `Nat` parameters only.
- A root with a parameter that is neither `Nat` nor a word (an enumeration such as `Bool`, data,
  a type) is refused with `argumentType: parameter i is not Nat or a word`.

Masking a word argument to its width at the entry would remove the caller obligation. It is
optional hardening, relevant only if certified objects become a third-party linking product.

## 2. The default never downgrades, and what shaped means

**No default-level `compile` exits 0 below the grounded level:** it writes a grounded artifact
or refuses by name; shaped and replay-only are reached only through `--shape-only` and
`--replay-only`, and the status line always states the level. The refusals that enforce this
at the default level (and under `--grounded`) are `ground.*` and `ground.multiroot` (naming
`--shape-only`), `shape.*` (naming `--replay-only`), `level.data-unread` (a data result the
data-result gate grounded without deciding its kernel reading; naming `--shape-only` and
`--replay-only`), and the parse-time refusals of `--machine` and of
`--stdin` without `--exe` (exit 2). `compile --exe --no-embed-cert` exits 0 with the line
`certification: none carried (--no-embed-cert): …`, which states what was checked at compile
time on an executable that carries no certificate; `check-cert` prints
`certification: replay-only (check-cert re-ran the replay; shape and grounding were not
re-checked)`. `tests-cert-text --default-level` is the full check of the rule, over every corpus
root, the bench array and pair roots and the word roots, run before a merge or a release; the
plain `tests-cert-text` checks a six-root sample of it.

When the certification level is not given on the command line, `compile` and `verify-exe`
enforce `--grounded`. Neither lowers the level on its own. A build the grounded check does not
cover is refused: nothing is written, and the refusal names the reason and the explicit flag
that would accept a weaker certificate (`Cli.levelHint`):

- `--machine` executables: refused at parse time (exit 2), naming `--shape-only`;
- builds with several roots: refused (`ground.multiroot`, exit 1), naming `--shape-only`;
- a root the shape check accepts and grounding refuses (for example a first-order data result
  of `Nat`s on the plain-RC route that the data-result gate below does not ground either):
  refused with grounding's own reason (`ground.*`, exit 1), naming `--shape-only`;
- a root the shape check refuses (`shape.*`, for example `shape.root`): refused, exit 1,
  naming `--replay-only`.

The suffix is `; pass --shape-only to accept a shape-checked certificate` or `; pass
--replay-only to accept a replay-only certificate`; the refusal's code is unchanged. An
explicit `--grounded` / `--certified` refuses the same cases the same way. An explicit
`--shape-only` or `--replay-only` builds at that level and records it in the status line and
the `.ix.cert` trailer. `IxCC.Correct.compileCore_default_grounded`
(`IxCCCorrect/CliCompile.lean`) states the consequence for `--exe`: whatever `compileCore`
returns for options without a level flag is indexed by `.grounded`, so an embedded executable
it returns was accepted by the grounded verifier and meets the shipped-file conclusion.

**What the shape check types.** HOOK (a) types root 0's result with `SrcShape.rcDataRootOk` /
`artDataRootOk` on the plain-RC route (`IxCC/Shape/Src/Tree.lean`): a `Nat`, or a first-order
constructor tree of `Nat`s that the root's reference-counted tree view reads at its readback
type, or a `String` result, read through its byte field (`SrcShape.strReads`, at `.arr .nat`).
On the zero-RC route it uses `SrcShape.rootOk` (`Nat` or an enumeration). The scalar grounding
check (HOOK (b), `Ground.Pipeline.resTy`) types `Nat` and enumeration results only. It needs a
declared type ending in a constant, and refuses a pair or a list with `ground.tier1:
resultType: …`.

**Array results are observable.** The observation every IR's semantics is compared at
(`Sem.Obs`, `IxCC/Sem/Result.lean`) has an array case, `Obs.arr`: an `Array` value, and a
`ByteArray` (whose bytes are `Nat` literals below erasure), is observed as the list of its
elements' observations (`Lam.Erase.Proof.obsV`, `Anf.obsV`, `Fir.obsV`). A value observable
without this case observes as before. Whether a root with such a result is accepted is still the
shape check's decision above.

- **Data root, grounded by the data-result gate.** For `-o` builds on the plain-RC route, when
  the scalar check refuses the result type, `compile` runs the data-result gate
  (`Compile.checkGroundReplayExt` on `--no-opt`, `Exe.Cert.checkArtifactGroundedExt` on `--opt`;
  both call `IxCC.Correct.groundCheckExtRes` in `IxCC/Ground/ExtRes.lean`). It reads the result
  as a first-order type over `Nat` and decides two things:
  - `groundCheckExt` with `Nat` arguments;
  - the canonical facts the soundness proof needs (`extResCanonB`). For a pair: `Prod`'s
    inductive, constructor and projections. For a list: the list basis and the stored
    canonicalization keys.

  If the gate accepts, the recorded level is `grounded` with no note, at the default level and
  under `--grounded`. Which status line is printed depends on `dataResShapeB`, decided on the
  shape certificate the shape check returned (`IxCC/Ground/ExtShape.lean`):
  - It holds for `Nat`, enumerations, words, `ByteArray`, `Array T`, and pairs and lists of them. The
    line is then `certification: grounded, data result (…; IxCC.Correct.checkGroundReplayExt_direct,
    …)`, or `grounded, data result (HOOK (a) array shape …_direct)` on the array route, where the
    grounding also runs the trap-free decisions. A word is read
    through `Program.asWord?` (the result-side reading `foValExtRPB` / `FoValExtR`), so a
    returned word may carry any proof field and parameter slots; arguments keep the exact tower. An
    `Array T` result (`FoValExtR.array`, read back element by element by `kreadExt`) is grounded
    when `T` is. Measured with words as `ByteArray` bytes (`blake3` `Blake3Bench.mkInput`; `entry` with
    `--equations` only), `Array UInt32` (`ArrayQsortBench.mkArray`) and `Array Nat` (`Blake3Bench.sched0`),
    each on `--opt`, `--no-opt` and `--equations`. No fixture in the tree has a root that returns
    a word directly from `Nat` arguments, so a bare word result is not measured.
  - It fails for `Option` and shapes outside its local
    check. The grounded level then refuses the root (`level.data-unread`, exit 1, nothing
    written, naming `--shape-only` and `--replay-only`): the theorems the gate has conclude only
    for a kernel reading of SrcEval's value (`foValExtRPB … sv eo = true`), which is not a
    grounded output.

  A data root has no executable (`exe.result`), so there is no trailer for it and `verify-exe`
  never reports this level.
- **`String` result, grounded by the `String`-result gate.** For `-o` builds on the plain-RC
  route, under the trap-allowing shape check with the trap-free decisions, a root whose declared result is the `String` of
  the pinned `String.ofByteArray` is grounded by the `String`-result gate instead of the
  data-result gate (`Compile.checkGroundReplayAStr` on `--no-opt`,
  `Exe.Cert.checkArtifactGroundedAStr` on `--opt`; both call
  `IxCC.Correct.trapFreeAStr` in `IxCC/Exe/CertTrapFree.lean`: `IxCC.Correct.groundCheckAStrRes` (`IxCC/Ground/StrRes.lean`) and the trap-free decisions `trapFreeOn` on the same closure). The result is read through
  its byte field: the gate decides the array check on the root's closure, the root stored at
  `Nat → … → String`, the `String` structure (`String.ofByteArray`, two fields, the first the
  `ByteArray`, projection 0 its field 0) and the `ByteArray` facts. The root is accepted only
  where `strResShapeB` also holds of the shape certificate: root 0's result shape is a data
  entry whose constructor is `String.ofByteArray` with a field 0 that `resShapeB` accepts at
  `ByteArray` (as `dataResShapeB` for a data result). Its theorems
  (`IxCCCorrect/GroundStrRes.lean`: `checkGroundReplayAStr_direct`,
  `checkArtifactGroundedAStr_rc_direct`, `checkArtifactGroundedAStr_rcOpt_direct`) say: a value
  the object returns is the view of SrcEval's value `sv`, `sv` is `String.ofByteArray b …`, `b`
  has a kernel reading `eBA` at `ByteArray` (`strRes_readsT`), and in every kernel model field
  0 (`.proj String 0`) of the kernel application of the root to the arguments denotes what
  `eBA` denotes; the source never traps on the input (`trapFreeAStr_noTrap`); the object is
  stuck at no clock. The line is `certification: grounded, data result: String result, read
  through its byte field (…)`. The validity-proof field is not read: the theorem is about the
  byte field, not about the `String` as a whole, and it relates the object's value to the
  reading through SrcEval's value, not through a reading of the returned observation itself. A
  refusal is `ground.strResult` naming the decision that failed (`strResIds`,
  `rootCheckStrRes`, `strResStored`, `byteArrayStored`, `byteArrayCanon`, `checkArrL: <parts>`,
  …, `trapFree.lets`, `trapFree.arrayLt`, `trapFree.emptyRec`, `trapFree.emptyCases`,
  `trapFree.blob`, or `strResShape`).
- **Data root, shape check accepts, both grounding checks refuse.** The default level and
  `--grounded` refuse it with grounding's own `resultType` refusal, which also carries the
  data-result gate's (`ground.tier1: resultType: …; data-result grounding: …; pass --shape-only
  to accept a shape-checked certificate`). `--shape-only` accepts the root without a note,
  prints `certification: shaped (…)`, and records `shaped`.
- **Root the shape check refuses.** The default level, `--grounded` and `--shape-only` refuse
  it with the hook's own refusal (`shape.root: …; pass --replay-only to accept a replay-only
  certificate`). `--replay-only` builds it and records `replay-only` in the trailer.
  `verify-exe` refuses such a file by default and under `--grounded` or `--shape-only`, and
  accepts it only under `--replay-only`.

**Data roots are objects, not executables.** The executable writer renders a `Nat` or a
constructor without fields, and declines a data root with `exe.result`. A data root is compiled
with `-o` and its result read by the caller (`benchmarks/comparisons/ixcc_harness.c`). `--exe`
stays declined. The data-result gate runs only for object output (`dataResults` in
`Cli.checkShapeGroundOrT` / `Cli.checkArtifactShapeGroundOrT`). The object-level statement at
the shaped level is `Compile.checkShapeRc_object_sound` (`IxCC/Compile/Proof.lean`,
`--no-opt`). On every covered input of the root's arity:
- a value the linked object returns is the root's view (`front.view 0`, the tree view at its
  readback type) of a value SrcEval returns;
- the object goes wrong at no clock.

At the grounded level the statement is `IxCC.Correct.checkGroundReplayExt_object_sound`
(`IxCCCorrect/GroundExtRes.lean`, `--no-opt`). Hypotheses:
- the plain-RC replay and `checkShapeRc` accepted;
- `Compile.checkGroundReplayExt` returned `(args, res)`.

Conclusions:
- `args` is `n` `Nat`s, and root 0 is the claimed target at kernel key `κ root`;
- on every covered input `ns`, the object goes wrong at no clock;
- a value `w` the linked object returns is `front.view 0` of a value `v` that `Src.run` returns
  on `ns`;
- for every model `M` and every kernel reading `eo` of `v` at `res` (`foValExtPB … res v eo`),
  `eo` denotes what the kernel application `κ root` to the numerals of `ns` denotes.

The kernel half is stated **per `eo`**, the way `groundCheckExt_sound` states it. The theorem
does not prove that every returned `v` has a reading `eo`; by itself its claim is: when
SrcEval's value reads back as a kernel term, that term is the kernel's meaning of the call. It
also concludes that the kernel application `κ root` to the numerals of `ns` denotes, in every
model.

**The direct statement** (`IxCC.Correct.checkGroundReplayExt_direct`,
`IxCCCorrect/GroundExtDirect.lean`; `checkArtifactGroundedExt_rc_direct` and `…_rcOpt_direct` on
the artifact paths; `checkGroundReplayAExt_direct` and the two artifact twins on the array route,
which also conclude that SrcEval never traps on the input, from the trap-free decisions the gate
runs: `trapFreeAExt_noTrap`). It takes one more hypothesis: `dataResShapeB` on the shape certificate,
at the grounded result type. On every covered input `ns`:
- every value the object returns is `some o`;
- `kreadExt` reads a kernel term `eo` off `o` alone;
- for every model `M`, `φ` and `ρ`, there is an `X` that `κ root` applied to the numerals of
  `ns` denotes and that `eo` denotes.

This is the form of `SameDenotation`, which the scalar `Agrees` uses. SrcEval's value does not
appear in it. The proof composes the object theorem, lemma (i) (`ExtShape.dataRes_reads`: the
shape judgment's value typing at the root's instance gives a reading) and lemma (ii)
(`ExtRead.kreadExt_of_view`: that reading is the one `kreadExt` takes off the tree view).

On the `--opt` route the statement is `IxCC.Correct.checkArtifactGroundedExt_rcOpt_object_sound`
(`IxCCCorrect/GroundExtRes.lean`), with the same conclusions. Hypotheses:
- the plain-RC optimised replay (`runOptRc`) produced the artifact;
- `Exe.Cert.checkArtifactShape` accepted its projection at the root's arity;
- `Exe.Cert.checkArtifactGroundedExt` returned `(args, res)`.

It composes `checkArtifactGroundedExt_ground` and `groundCheckExtRes_sound` (the kernel half),
`Exe.Cert.checkArtifactShape_plainRc_notWrong` (never goes wrong) and
`runOpt_rc_sound` (the object refines SrcEval).
`IxCC.Correct.checkArtifactGroundedExt_rc_object_sound` is the same statement for the
unoptimised plain-RC replay that `compile` checks through `Cli.compileCore` (a sidecar or a
given certificate), from `rc_sound_of_neverWrong`. All three are object-level: there is no
file-level theorem for `-o` (§9), and what the harness reads from the heap object is its own
decoding of the view.

The trap-allowing shape check on the plain-RC route (`checkShapeRcT`, `--no-opt`;
`checkArtifactShapeT`, `--opt`) accepts the same roots: `rcDataRootOk`, a `Nat` or a
first-order data root. Its object statement is `Compile.checkShapeRcT_object_sound`. On every
covered input:
- a value `w` the linked object returns is the root's view of a value SrcEval returns, **or**
  SrcEval traps on that input;
- the object is stuck at no clock.

`Exe.Cert.checkArtifactShapeT_plainRc_notStuck` gives the `NeverStuck` premise on the `--opt`
route. A data root still has no executable. The trap-allowing executable theorems keep their
form, and `IxCCCorrect/ShapedT.lean` now takes its premise from
`checkArtifactShapeT_plainRc_notStuck`.

The benchmark fixtures with a non-`Nat` `entry`, and the level each is built at (`--rc on
--opt`). The ones the default level does not cover carry an explicit level flag in the
benchmark runner's fixture table (`benchmarks/runner/Peers.lean`, `levelFlags`), with the
reason, and every build record (`build.json`) records the level the binary got:

| fixture | `entry` result | level | why |
|---|---|---|---|
| `list-qsort` | `Nat × Nat` | grounded, data result (not re-measured: its `.ixe` is not in the tree; same result type and route as `const_fold`) | data root the shape check types; the data-result gate grounds it; `dataResShapeB` holds of `Nat × Nat` |
| `reverse` | `Nat × Nat` | grounded, data result (not re-measured, as `list-qsort`) | as `list-qsort` |
| `const_fold` | `Nat × Nat` | grounded, data result (measured on `--opt`, `--no-opt`, `--equations`) | as `list-qsort` |
| `rbmap_checkpoint` | `Nat × Nat` | replay-only, `--replay-only` | the shape check refuses `entry`'s own body in its first pruning round (`shape.root`). This is a checker refusal, not a producer gap; the missing rule is not yet identified |
| `binarytrees` | `UInt32 × List (Nat × Nat × UInt32) × UInt32` | replay-only, `--replay-only` | `UInt32` fields: the readback has no word leaf |
| `blake3` | `ByteArray` | grounded, data result on the array route (`…_direct`), measured for `Blake3Bench.mkInput` on `--opt`, `--no-opt`, `--equations`, and for `entry` with `--equations` | `ByteArray` is a one-field wrapper of `Array UInt8`; the readback type is `.arr .nat` (bytes as numbers) |

Array results on plain RC are read as arrays (`.arr`) whether or not the closure calls an array
primitive: the table admits `Array.mk` whenever its pin checks, so erasure lowers every `Array`
value to an array (`Recheck.Readback.hasArray`). `discover` refuses an array position on a route
without array lowering by name; the immortal route (`--rc off`) refuses such roots earlier, at its
Nat-or-enumeration root check.
The checks cover `Array Nat`, `Array` of a pinned word (elements read as numbers), `ByteArray`, and
arrays of arrays or of constructor trees, at the root or as a constructor field. Measured at `--shape-only`:
`ByteArray` (`blake3` `entry`, `Blake3Bench.mkInput`), `Array UInt32`
(`ArrayQsortBench.mkArray`) and `Array Nat` with no array primitive (`Blake3Bench.sched0`). At the
default level all four are grounded, data result on the array route (`…_direct`). Refused:
- a one-field wrapper of an array whose elements are not numbers or words;
- a wrapper read through a wrapper (a structure whose one field is a `ByteArray`);
- a wrapper as an array element (`Array ByteArray`);

The theorems of §1 say nothing about these fixtures. For the grounded and shaped ones, the
statements are the object-level ones above. A `List Nat` result is grounded only when the
environment stores the canonical list facts (`listResFactsB`). Otherwise the default level
refuses it, naming `--shape-only`; `sharedReverse` in `fixtures/rc/real-source` is one example.

`verify-exe` defaults to `--grounded` and verifies at the level the trailer records, never
below the level asked for: a shaped or replay-only file needs `--shape-only` or `--replay-only`.

The trailer (format 3, `IXCERT\0\3`; formats 1 and 2 are refused by name) also records the
replay route of its certificate (`plain`, `opt`, `rc`, `rcOpt`), the shape route, and ships the shape certificate:

- **Route.** A trap-allowing bit names the shape discipline: scalar (`NeverWrong`) or array
  (`NeverStuck`: the source may trap and the file reports the trap). `verify-exe` replays once,
  on the recorded route, and never retries another route. A standard-input file must record
  trap-allowing. At the grounded level both routes are trap-free: the array and standard-input
  routes' grounding runs the trap-free decisions. The payload records no trap-free claim; a set
  bit of byte [9]'s low nibble beyond the executable kind is refused (`invalid exeKind byte`).
- **Shape certificate.** The verifier decodes the shipped certificate (`Shape.Codec`) and checks
  it (`certOk` or `certOkT`, then the root check). It never runs the shape producer. A file
  whose certificate is missing, does not decode or does not check is refused. The shape
  theorems hold for any certificate that passes these checks, so the producer is not trusted.
  `Shape.Codec.decode_encode` shows that what the compiler encodes, the verifier reads back.
- **Target profile.** A bit records whether the executable was compiled for `x86_64-modern`
  (otherwise `x86_64-base`). Both `--isa base` and `--isa modern` carry full grounded
  `--exe --embed-cert` trailers replayed by `verify-exe` (`Check.core`, `Check.coreBytes`);
  `--isa avx512` with `--embed-cert` is refused (§4).
- `Exe.Cert.verifyExeBytesCertified_grounded_route` and `…_shaped_route` state which verifier
  accepted, by the recorded route.
  - Shaped, trap-free: `shipped_of_verifyExeBytesCertified_shaped_trapFree` gives
    `CorrectTodayShippedNoWrongAt`.
  - Shaped, trap-allowing, not standard input: `…_shaped_trap` gives `CorrectTodayShippedNoStuckAt`.

**Shaped (plain executables).** The theorem is
`IxCC.Correct.correctTodayShippedNoWrongAt_of_verifyExeBytesShaped` (`IxCCCorrect/Trailer.lean`).

- Hypothesis: `verifyExeBytesShaped … limits = .ok vs` at any `limits`, and `exeKind = .plain`.
- Conclusion: `CorrectTodayShippedNoWrongAt`. On every finite trace of the shipped file:
  - `Exe.Plain.PlainExeOutcome` holds against **SrcEval**, IxCC's own source evaluator, on the
    program the replay rebuilt from the certificate;
  - the `goesWrong` disjunct is empty (`fun _ => False`);
  - `Kept` holds unconditionally.
- What shaped does not give:
  - no kernel-meaning statement;
  - SrcEval's adequacy to the kernel is assumed, not proved;
  - the certificate is bound existentially (`SourceToday`, `IxCCCorrect/Today.lean`, weakness W1).
- On the array route (`trap-allowing`), the verifier is `verifyExeBytesShapedT`;
  `checkArtifactShapeT` gives `NeverStuck`. The file theorem is
  `IxCC.Correct.correctTodayShippedNoStuckAt_of_verifyExeBytesShapedT`
  (`IxCCCorrect/ShapedT.lean`). Its conclusion, `CorrectTodayShippedNoStuckAt`, has:
  - `PlainExeOutcomeT` against SrcEval with an empty escape: a trap is reported where the
    source traps, never printed as an answer;
  - `Kept`, unconditionally.
- `shipped_of_verifyExeBytesCertified_shaped` connects the verifier that `verify-exe` and
  `compile` actually run (`Exe.Cert.verifyExeBytesCertified`) to these theorems. For a plain
  file at the shaped level, its acceptance gives the scalar conclusion or the trap-allowing
  one. A standard-input file at the shaped level is accepted by `verifyExeBytesShapedBytes`,
  which has no file-level theorem here.
- For `--machine`, the theorem is `machine_shippedNoWrong_of_verifyExeBytesShaped` (same file).
- With several roots, the file theorems speak about the claim's target (root 0). At compile
  time, `checkAllRootsShape` checks the shape of every root.

**Replay-only** (`--uncertified` / `--replay-only`).

- No shape check runs.
- The theorem is `IxCC.Correct.correctToday_of_verifyExeBytes` (`IxCCCorrect/Today.lean`).
  Its conclusion `CorrectToday` keeps the `goesWrong` escape: an input on which SrcEval is
  stuck constrains nothing.
- `CorrectToday` is defined at `Src.KernelFront.defaultLimits`. Its ingredient
  `Exe.Cert.verifyExeBytes_sound_at` holds at any limits.
- The four theorems `Exe.Plain.verifyExeBytes_{plain,machine}{,_trailer}_sound` bind
  `srcEval` and `goesWrong` existentially and say nothing on valid input. They are not part
  of this claim.

## 3. Resource failures: safety and partial correctness only

No tier claims termination, or an answer on any given input. The `Claim` built in §1 has
`tiers.total := false`.

- **`Tier1` does not constrain failing runs.** A run may write nothing, report a resource
  failure, or be killed, on any input. If an executable reports overflow on every input, the
  theorems still hold for it.
- **`PlainExeOutcome`** (shaped and replay-only) has these escapes on every well-parsed
  input:
  - a reported `.heap`, `.stack` or `.natOverflow` failure;
  - an empty trace after start-up (`ρ = []`).
- **`Nat` is a 63-bit tagged word on the default routes.**
  - Any value at or above 2^63 reports `natOverflow`.
  - An argument too large for the word is reported the same way: `parseArgsList` returns
    `.overflow`.
- **Heap and stack are bounded** by the claim's `region` and `stack` sizes. `LayoutIs` ties
  those sizes to the file's segments.
- **`--rc auto` may fall back to the immortal policy.** That policy never frees, so the
  fallback can turn a run into a heap failure.

## 4. What is refused

| Request | Result |
|---|---|
| `--bignat`, `--bignat-lib` | Refused, exit 2: unknown options (the route is retired). |
| `--nat-cells` | At `--grounded` (default) with `--exe --embed-cert`: ships a hardened Mode `0x03` `.ix.cert` executable verified by `Exe.Cert.CellsGrounded.verifyCellsGroundedExe` with full `IxCCCorrect.CellsShipped` / `IxCC.Exe.Cells.Kept` arbitrary-precision `Nat` soundness. Refused at `--shape-only` (exit 2). At `--replay-only` without `--emit-cert` / `--embed-cert`, runs the fast uncertified staging route (no certificate, no replay; refuses closures carrying definition assertions with `assert.route`). |
| At the default level (or `--grounded`), a program that grounding or the shape check rejects | Refused, exit 1, nothing written; the message names `--shape-only` after a grounding refusal and `--replay-only` after a shape refusal (§2). The default never lowers the level; the only route change is from the scalar shape check to the array route (§1), at the same level. |
| A root the shape check types whose result type the scalar grounding check refuses (`resultType`: a first-order data result of `Nat`s on the plain-RC route), `-o` | Grounded if the data-result gate accepts and `dataResShapeB` holds (§2); if the gate accepts and `dataResShapeB` does not hold, refused at the default level and under `--grounded` (`level.data-unread`, naming `--shape-only` and `--replay-only`). Otherwise refused at the default level and under `--grounded` (`ground.tier1: resultType: …; data-result grounding: …; pass --shape-only …`). |
| At the default level, `--grounded` or `--shape-only`, a root whose result the shape check does not type (anything but `Nat`, on the plain-RC route a first-order data tree of `Nat`s, and on the zero-RC route an enumeration) | Refused (`shape.root: …; pass --replay-only …`). |
| A root with a `String` parameter | Refused by name: `shape.strParam` where the shape check refuses it, `ground.strParam` where grounding does. A caller's bytes need not be valid UTF-8, and no shell entry check decides that they are. For grounded UTF-8 string input on `--exe --stdin`, take `ByteArray` at the root and call standard `String.fromUTF8?` (backed by `IxStringEquations.ByteArray_validateUTF8` from `ix compile --equations`). |
| A root with a `String` result, at the default level or under `--grounded` | `-o` on the plain-RC route: grounded by the `String`-result gate and `strResShapeB` (§2), status line `grounded, data result: String result, read through its byte field (…)`; a refusal of the gate is `ground.strResult` naming the failing decision, and a grounding refusal before the gate is reached is `ground.strResult: root 0 returns a String, read through its byte field; the String-result gate is not reached: …`. `--exe`: refused (the gate runs for objects only, so the grounded level refuses with `ground.strResult`; at `--replay-only` the executable writer refuses with `exe.result`). Under `--shape-only` it is shaped: String result, read through its byte field (`SrcShape.strReads`, at readback type `.arr .nat`). |
| `--exe` on a root whose result is data (anything but a `Nat` or a constructor without fields) | Refused (`exe.result`) at every level; compile it with `-o` (§2). |
| `--machine` or several roots at the default level or under `--grounded` | Refused, naming `--shape-only`. |
| `verify-exe` on a file whose trailer records a level below the requested one | Refused. |
| `thread-exe` / `threads` / `--threads` | Refused, exit 2. Thread executables link a worker object that no certificate replay checks, and `thread-exe verify` checks headers only. |
| `--check-ct` or `--split-recheck` without `--experimental` | Refused, exit 2. |
| `--isa avx512` with `--exe`, without `--no-embed-cert` | Refused, exit 2. The trailer records only `x86_64-base` or `x86_64-modern`. |
| `--no-embed-cert` together with `--embed-cert` or `--cert-mode` | Refused, exit 2. |

## 5. Experimental and advisory

These are outside the claim. Their output is not bound to the certificate, the claim or the
trailer.

- **`--experimental --check-ct`.** It runs the constant-time taint checker (`X86.Ct`) on the
  compiled object's root exports.
  - It does not check the executable's shell.
  - `verify-exe` does not re-run it.
  - No ISA is bound.
  - It accepts `lzcnt` / `tzcnt` on secret operands.
- **`--experimental --split-recheck`.** It replays the back half per function
  (`Recheck.Split`). The equalities with the monolithic route (`Recheck/Split/Proof.lean`) are
  not part of the checked build.
- **Shells and threads.** No CLI route reaches the Net, Session, Io or Stream shells. Their
  capstones take traces as hypotheses, and the seccomp proofs use a simplified BPF model.
  Threads are refused (§4).

**No constant-time claim is made for IxMP or anything else.** IxMP `Field` code branches on
secret data.

## 6. Processor and ISA assumptions

- **Default builds target `x86_64-base` across every certified route.** Every route (zero-RC,
  plain-RC, `--opt`, `--stdin`, and `--nat-cells`) threads `cfg.isa` into `Xv.Select.selectFor`.
  At the default `x86_64-base`, selection demotes `mulx` to `mul r/m64` and keeps shifts and
  rotates portable (SIMD rotates by whole bytes stay `psrld`/`pslld`/`por`; `pshufb` is emitted
  only for `modern`/`avx512`). `--isa modern` (`x86_64-modern`: Broadwell 2014+ / Zen 1 2017+)
  opts into SSSE3 (`pshufb`), SSE4.2/POPCNT, ABM/LZCNT, BMI1, BMI2 (`mulx`, `shlx`/`shrx`/`sarx`,
  `rorx`), ADX carry chains, AVX2, AES-NI, and PCLMULQDQ; `--isa avx512` (`x86_64-avx512`: Ice
  Lake+ / Zen 4+) additionally permits modern AVX-512 and SHA-NI extensions.
- **The profile is derived from the shipped code, not trusted from metadata.** `compile`,
  `check-cert` and `verify-exe` print `requires: x86_64-base`, `requires: x86_64-modern`, or
  `requires: x86_64-avx512`, read directly off the replayed program (`Exe.Cert.requiredIsaOf`,
  sound by `requiredIsaOf_within`). `verify-exe --isa base|modern|avx512` refuses (exit 3) an
  executable that requires more. The check covers the backend program, and no callee escapes it:
  an executable links no code from outside the program (the writer refuses relocations). The
  executable shells (startup, the standard-input reader, the machine driver) sit outside it, and
  are base-tier by theorem whatever they are built for: `X86.Exe.shell_allows_base`,
  `X86.Exe.Bytes.shell_allows_base` and `X86.Exe.Machine.shell_allows_base`. `verify-exe` replays
  for the recorded `x86_64-base` or `x86_64-modern` profile, so `--isa modern --exe --embed-cert`
  carries the full grounded shipped-file theorem; `--isa avx512 --exe` still needs `--no-embed-cert`
  and `--isa avx512` objects are checked with `check-cert --isa avx512`.
- **The processor model is IxCC's own.**
  - Its decoder and semantics define `Unspecified`, `ByteEval` and the traces the theorems
    quantify over.
  - The table has 345 rows (`X86.Table.Op.rows`).
  - `docs/x86-reference-model.json` maps 288 of them, by source inspection, to entry points of
    the pinned Sail x86 model.
  - The other 57 rows (BMI2, ADX, SSSE3, POPCNT, LZCNT, PCLMUL and others) have no reference
    mapping. They rest on IxCC's semantics alone.
  - No reference execution has been run, and no agreement with the reference has been proved.
- **`.rodata`, the seccomp filter and the message data are mapped executable.** They share the
  read-and-execute `PT_LOAD[0]`. No segment is both writable and executable.

## 7. Kernel limits

`--max-*` and `IX_KERNEL_*` raise the kernel's admission limits. The verifier theorems cover any
limits:

| Level | Theorems |
|---|---|
| grounded | `Exe.Cert.verifyExeBytesGrounded_sound`, `correctGroundedShipped_of_verifyExeBytesGrounded`; arrays: `Exe.Cert.verifyExeBytesGroundedT_sound` through `verifyExeBytesGroundedAT_T`, `correctGroundedShippedA_of_verifyExeBytesGroundedT`; never traps: `neverTraps_of_verifyExeBytesGrounded`, `…GroundedAT`, `…GroundedBytes` |
| shaped | `verifyExeBytesShaped_sound_at`, `correctTodayShippedNoWrongAt_of_verifyExeBytesShaped`; arrays: `verifyExeBytesShapedT_sound_at` |
| replay-only | `Exe.Cert.verifyExeBytes_sound_at` |

`IxCC.verifyExeBytesCertified_sound_at`
(`IxCC/VerifySound.lean`) also holds at any limits.

The limits enter the conclusions only as the limits kernel admission and ingress ran at
(`ClosureAccepted`, `Claim.kernelLimits`, `Admits`). Raising them admits more environments and
does not weaken what is said about an admitted one. Only the replay-only packaging
`CorrectToday` is stated at `defaultLimits`.

## 8. What `verify-exe` checks and what it does not

- **Without `--expect-target ADDR` / `--expect-env ADDR`**, `verify-exe` accepts any
  self-consistent file. The conclusion is about the target and environment the file's own
  trailer names. A consumer who wants a particular program must pass both options.
- **The certificate is untrusted throughout.** The theorems hold for every certificate and
  shape certificate the producer proposes.

## 9. Trusted base

The theorems hold under the following assumptions.

- **Lean.** Lean's kernel checks the proofs. The CLI checker is compiled Lean code, so the Lean
  compiler, runtime and the `@[extern]` / `@[implemented_by]` / `@[csimp]` declarations listed
  in `docs/trusted-externs.json` are trusted to implement the functions the theorems are about.
- **The CLI shell.** Everything `compile` and `check-cert` decide after reading their inputs is
  one pure function, `Cli.compileCore`. The exception is `compile --no-opt` without a sidecar,
  or a given certificate. That run goes through `Cli.defaultPlan?`: an IO wrapper
  around `Compile.check` and `Compile.build`, with its own trailer embedding (`embedOutput`),
  which also verifies its output. `compileCore` covers:
  - the `--rc` policy choice and the inline-budget retry;
  - the certificate checker, including the `--isa` gate;
  - the seed-closure check;
  - the shape and grounding checks of the level enforced, a refusal of which declines the
    build (the level is never lowered without a flag);
  - the executable build;
  - the tier check.

  `Cli.compilePlan` reads the closure, sidecars and certificate, calls
  `compileCore` once, then prints and writes what it returned. The following theorems are
  stated about that function (`IxCCCorrect/CliCompile.lean`, fenced in
  `IxCCCorrect/Fence.lean`):
  - **`--exe` at the grounded level: the default output, covered end to end**
    (`compileCore_embedded_grounded`). `compile --exe` embeds the `.ix.cert` certificate by
    default; `--embed-cert` names the default. `compileCore` builds the file, runs
    `Exe.Cert.verifyExeBytesCertified` on it, and returns it only on acceptance with the claim
    it built, so the returned executable carries the verifier's acceptance of its exact bytes.
    Through `verifyExeBytesCertified_grounded` and the three shipped-file theorems (§3), the
    written file meets `LayoutIs ∧ Tier1 ∧ Tier2` (`Tier1Stdin` for `--stdin`). These hold over
    the verified claim, whenever that claim names a role table.
    `compileCore_default_grounded` adds that without a level flag the level is `.grounded`:
    `compileCore`'s result is indexed by the level the options enforce, so a default build
    cannot return an executable embedded at a weaker level.

    Under `--no-opt` without a sidecar, the embedded file comes from `Cli.defaultPlan?`
    instead. That route runs the same verifier on its output, and
    `compileCertifiedGrounded_sound` covers the core it wraps.
  - **`--exe --no-embed-cert`: not covered** (`buildExecutable_plain`). The bytes written are
    the `Exe.build` image of the artifact the certificate checker and the grounding check
    accepted, the same image the default wraps in its trailer. No theorem states
    `Tier1`/`Tier2` of the trailer-less image on the optimised routes. `compile` notes on
    standard error that such an executable carries no certificate and no end-to-end claim.
    `--isa avx512 --exe` needs `--no-embed-cert`, because the trailer records only `x86_64-base` or `x86_64-modern`.
  - **`-o`: not covered.** The object is `artifact.object` of the same accepted artifact. An
    object file carries no end-to-end claim: what it does depends on the program it is linked into, and
    linking is outside the model.

  Outside every theorem:
  - the IO around `compileCore`: reading files, writing bytes, printing;
  - argument parsing;
  - the check that `compilePlan` writes exactly the bytes `compileCore` returned, which is
    established by reading.

  `verify-exe` (`Cli.verifyPlan`) applies the file-level theorems to the bytes it accepted.

  **Cost of the default.** Embedding means every `compile --exe` builds the trailer and runs the
  executable verifier on the result, roughly the cost of a `verify-exe`. Measured wall clock,
  two runs each on one machine:

  | Fixture | `--no-embed-cert` | default (embedded) |
  |---|---|---|
  | `fixtures/corpus/grounding/decide.ixe` | 0.5–0.6 s | 0.9 s |
  | `fixtures/corpus/phase1-scalar/scalar.ixe` (`Scalar.factorial`) | 7.3–8.6 s | 10.6–17.2 s |

  On `scalar.ixe`, peak memory rose from about 300 MB to about 410 MB. The trailered file
  carries the certificate and the environment: 121 KB against 3 KB for `decide`, and 2.7 MB
  against 4 KB for `Scalar.factorial`.
- **IxCK.**
  - Its reader and admission.
  - Its model-existence theorem, from which `HasModel` comes.
  - The existence of a set theory with the kernel's universe chain (§1).
- **Hashing.** BLAKE3 identifies the committed environment, the claim and the core image. That
  the bytes a user holds are the bytes a digest names is a computational assumption, made
  outside Lean (`IxCCCorrect/Tiers.lean`).
- **The machine.**
  - IxCC's x86-64 decoder and semantics (§6).
  - The Linux process, loader and system-call model (`X86.Exe.Process`, `LoadedFile`).
  - The seccomp filter model.
  - For every row beyond the x86-64 base, the processor's support for its extension: BMI2
    (`mulx`, `shlx`/`shrx`/`sarx`, `rorx`), ADX (`adcx`/`adox`), LZCNT, TZCNT (BMI1), SSSE3
    (`pshufb`) and POPCNT (SSE4.2); `requires:` names the tier a file needs.
