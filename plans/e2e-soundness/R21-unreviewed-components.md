# R21: unreviewed components (zk variants, usage annotations, x86 encoders and machine seams)

Reviewer: R21-unreviewed-components. Read-only. Nothing was built or run.
Trees: Ix `/home/sam/repos/ix.e2e-soundness` at `29e4825e0` (contains `38f37fa67`); CertiFRI
`/home/sam/repos/CertiFRI.audit-05` at `784c2b8`. Paths below are relative to the Ix tree
unless prefixed `CF:` (CertiFRI). Every finding was confirmed by reading only.

Summary: no CRITICAL, HIGH or MEDIUM soundness hole found in the three areas. Six LOW and
several INFO items, most of them scope or documentation gaps for properties that are not
soundness properties: privacy, performance contracts, and CPU features.

---

## A. Zero-knowledge variants

### What exists
- **Modes.** `ix compress --mode stark|stark-zk` (`Ix/Cli/Options.lean:299-314`). The envelope
  byte at `magic.size+6` selects zk (2) or transparent (1) (`Ix/Cli/StarkShrinker.lean:83-90`).
  Six zk shrinker keys are pinned in `tools/formal-aiur.keys:37-39,43-45`, separate from the
  transparent keys (`:34-36,40-42`).
- **Verifier.** `checkOuter` (`Ix/Cli/BatchVerifier.lean:511-570`) runs
  `outerAcceptsStrict zk` and a Lean key check. For 1-hop wide proofs the fixed traces must be
  non-empty (`Ix/Cli/FormalAggregate.lean:1258-1260`), so the full live key check runs. For
  4-hop pinned proofs the fixed traces must be empty (`:1254-1256`) and the pinned-VK check
  runs. The Rust `zk` bit is cross-checked against the envelope (`:1237`).
- **Theorems.**
  - `Ix/Cert/MultiStark/OuterZkSound.lean`: `outerVerify_zk_sound` (:75),
    `outerVerify_zk_strict_sound_pinnedVk` (:245), and the 123.7 and 123 corollaries
    (:334-448).
  - A strict live-fixed zk checker: `outerVerify_zk_strict_checker`
    (`Ix/Cert/ProgramBridge/OuterTiling2Sound.lean:2678`).
  - `Ix/Cert/IxVMBridge/AdaptZk.lean` adapts the hiding statement, whose degree is at most
    2^(k+1), to the sharded Aiur statement.
  - R4 (round 2) matched the zk verifier step by step with Rust (A1-A27). I did not redo that.

### Answers
1. **Soundness coverage.** The zk verifier differs from the transparent one in these ways:
   - the height shift is +1;
   - a randomizer (`W_R = 4`) is added to the quotient commit;
   - a mask is added to stage 2 when more than one circuit is active;
   - the quotient has `2q` slices;
   - leaves are salted;
   - the seed and domains are different;
   - the LogUp boundary is masked.

   Dedicated zk theorems cover all of these. They are not covered by the transparent
   theorems. The bound is 123.7 bits instead of 124. The bounds instantiate for every
   `HidingPreset`: `outerZkSoundImportedBits_123_7_of_check` (:273) is generic over
   `pre : HidingPreset` and discharges NT ≤ 2^34, q < 2^16 and the SQ bound internally.

   Residual hypotheses on the 4-hop pinned path: `hT : fixedTraceOkZk` and
   `hRoot : preprocessedCommit = fixedRootZk` (:250-251). The verifier does not evaluate
   them. This is the known offline-key assumption, shared with the transparent 4-hop path and
   disclosed in `docs/security.md:99`. It is not new.
2. **In-circuit recursive verifier.** It never verifies a zk proof. Hops 1-3 are transparent
   in both ladders, and only the terminal hop is v6-zk, verified natively. No in-circuit zk
   theorem is needed, and none is claimed. The FixedHop mirror of zk checks named in the
   REPORT's "not covered" list does not exist, because no hop verifies a zk proof.
3. **Zero-knowledge claim.** The docs say "Lean-model ROM HVZK proved in CertiFRI; no hiding
   proof on Rust prover" (`docs/security.md:31-33,99`, `docs/claims.md:179-181,330`). The CLI
   banner says the same (`Ix/Cli/CompressCmd.lean:130`). This is honest. See A-1 and A-2.
4. **Prover choice of mode.** The claim does not bind the mode. Each mode is checked against
   its own pinned key. Both modes conclude the same outer statement about the claim, so
   choosing zk gains an adversary at most the difference between 124 and 123.7 bits. This is
   not a hole.

### Findings
- **A-1 (LOW, privacy scope).** The concrete HVZK instance does not provably cover the
  executed parameter range.
  - `CF:Proofs/CertiFriProofs/Exec/Zk/V6ZkHvzk.lean:1280`
    (`goldilocksExt3_ultraCompact400KBZk_hvzk`) is stated only for the lb4/q55 preset and
    requires `logTraceHeight ≥ 10`, through `2·q·arity + 2 ≤ N` (`blindingOk_of_query_budget`,
    :1165). No concrete instance exists for the shipped lb5 presets (q = 44, 45, 47) or for
    balanced/fast. Only the generic `v6Zk_hvzk` (:1036) under a `BlindingOk` hypothesis covers
    them.
  - The Rust key rule `min_zk_log_degree = log2(nextPow2(q·2^a + 2·D))`
    (`CF:multi-stark/src/p3_adapter/zk.rs:173-181`) admits height 2^9 for q = 55, a = 3, D = 3
    (446 rounds up to 512). That is below the Lean instance's bound.
  - Concrete input: a v6-zk proof whose outer system has an active circuit of log height 9.
    The concrete Lean HVZK theorem does not apply to it.
  - Undetermined: whether `blindingOk_of_closed_query_budget` (:1179) gives the tighter count
    that Rust uses.
  - The model prover (`v6ZkRealAlgProver`, with commitments modelled as uniform digests,
    `CF:.../P3/ByteZkObligations.lean:13-16`) is not the Rust prover in any case, as disclosed.
- **A-2 (LOW, label).** `docs/ixcc-x86.md:57` calls IxCC Mode 0x02 a "succinct/ZK envelope".
  The executed decoder rejects every non-`soundness` certKind and any non-empty `proofBytes`
  (`IxCC/IxCC/Exe/Cert.lean:683-691`). Mode 0x02 is replay-only, so no ZK exists there.
- **A-3 (INFO).** The open items R4-1 to R4-4 and C3-3 (no tamper tests of the hiding fields,
  no lb5 zk vector) still stand. I did not re-file them.

**Honest claim today.** "`--mode stark-zk` outer proofs have proved classical byte-ROM
soundness of 123.7 bits for the one outer verifier. Under pinned 4-hop keys this holds only
given offline fixed-root facts. Hiding is a design goal, backed by an HVZK theorem about a
Lean model prover at the lb4/q55 preset. No hiding property is proved for the shipped prover."

**Needed for a theorem-backed privacy claim.**
- Concrete HVZK instances for all six zk presets.
- A proof, or an executed key check, that every active circuit meets the blinding budget the
  theorem uses.
- A refinement from the Rust or CUDA prover (salt derivation, interleaved blinding rows,
  randomizer, mask) to the model prover. Without it, keep the current disclaimer.

---

## B. Usage annotations and the in_place/unboxed checkers

### What each annotation does
- **Assertions are checks, not transformations.** `@[no_rc]`, `@[no_alloc]`,
  `@[bounded_stack]`, `@[in_place]` and `@[unboxed]` are `Ixon.DefAsserts`
  (`IxCK/Ixon/Types/Modes.lean:365-390`). They are checked by `Recheck.DefAsserts.checkFunAsserts`
  (`IxCC/IxCC/Recheck/DefAsserts.lean:1-60`).
- **The only codegen effect is a gate.** `Own.Plain.CopyGate` (`Own/Plain/CopyGate.lean:1-66`)
  forbids `SmallInline` and `UnboxReturn` from copying asserted code into a weaker caller.
  `SmallInline.run_refines (A : Gate) P` (`Own/Plain/Proof/SmallInline.lean:2829`) and the
  `UnboxReturn` lemmas are quantified over every gate. A chosen annotation therefore changes
  which proved-correct rewrite fires, never the result.
- **Other annotations.** Let modes select only a policy label: R7 Task 3 found that a false
  mode yields a rejection or a misleading label. Field `@[shared]` is dropped before IxCC
  (`IxCC/docs/annotations.md:62`).

### Answers
1. **Refinement.** Ordinary behaviour-preservation theorems cover the annotated code.
   Annotations add no semantic transformation.
2. **Trusted or validated.** Annotations are validated by kernel-reducible checkers with
   soundness lemmas: `checkFunAsserts_inPlace_sound` (`DefAsserts.lean:1850`),
   `checkFunAsserts_unboxed_sound` (:1899), `checkNoRc_sound`, `checkNoAlloc_sound` and
   `stackWitness_depth_bound`. See B-1 for what those lemmas say.
3. **Malicious annotation or certificate.** Neither can cause miscompilation:
   - the gate is proof-irrelevant (answer 1);
   - `verify-exe` re-runs the assertion check after replay on every route, so a prover's
     certificate cannot skip it:
     - immortal, zero-RC and plain-RC, both optimized and unoptimized
       (`IxCC/IxCC/Exe/Cert.lean:505-590` and the duplicate at :900-985);
     - Mode 0x03 (`Exe/Cert/CellsGrounded.lean:386-398`).

   An asserted constant that the target does not reach is "not claimed" and named on output
   (`Cli.lean:1311`).
4. **R2-4.** Asserts are encoded in the definition bytes (`DefAsserts.toCode` and the
   extension byte), so they are part of the constant's address. IxCC reads them from the same
   hash-checked environment (`inp.kernel.rd`). IxCK ignoring them is harmless, because they
   carry no typing meaning. There is no gap between what was compiled and what the claim
   names. See B-3 for a labelling side effect.
5. **When checks run.** Both at compile time (`checkCert`, `Cli.lean:868-874`) and at verify
   time (the call sites in answer 3).

### Findings
- **B-1 (LOW, contract scope).** No theorem states the runtime effect of an annotation.
  - The soundness lemmas conclude syntactic facts about the raw program
    (`Cfg.Rc.ArrayNative.rawProgram`, before `ArrayInline` and `Lir.Opt`): reachability
    gates, `InPlaceCodeSafe`, `funUnboxedFir`, the absence of `.fail .natOverflow`.
  - `DefAsserts.lean:15-18` says the later passes are "covered by the compiler's
    behaviour-preservation theorems". Those theorems preserve results, not allocation, RC
    traffic or frame size.
  - No capstone consumes any assertion lemma. `IxCCCorrect/` has no reference.
    `Exe/Cert/Proof.lean:153,165` only exposes `checkWithReading … .isOk = true`.
  - So `@[no_alloc]`, `@[in_place]` and `@[unboxed]` are proved properties of an intermediate
    program, not of the emitted x86.
  - `IxCC/docs/annotations.md:6` sets the bar as "a checker with a proved theorem that covers
    its effect". That bar is not met as worded.
  - I found no pass that does insert an allocation, so I have no concrete miscompiling input.
    The issue is a gap in what is proved, not a demonstrated bug.
  - It is not a functional-soundness issue: stack and heap exhaustion are reported resource
    exits.
- **B-2 (INFO).** `IxCC/IxCC/Rt/Rc/Gen/Proof/InPlace.lean:21` says "Nothing in the pipeline
  emits a reuse yet". So `@[in_place]` today certifies the absence of copies and allocation,
  not that any reuse takes place.
- **B-3 (INFO, label risk).** A reveal claim can state a constant's asserts
  (`RevealDefnLE … OptEq asserts d.asserts`, `Ix/IxVM/Refinement/Claim.lean:490-495`). The
  same applies to `fieldModes` (:488). Such a claim is a byte fact only: no checker validated
  the assertion. Documentation should say so wherever reveals are described.

**Honest claim today.** "Usage annotations cannot change program results. Every route
re-checks them at `verify-exe`, against the program the verifier replayed. Each checker is
proved to establish its stated syntactic condition on the pre-optimization raw program. No
theorem yet says the emitted executable performs no allocation, no RC operation or no copy."

**Needed for a theorem-backed claim.**
- Either run the checkers on the final `Lir` or Xv program,
- or prove that `ArrayInline`, `Lir.Opt`, selection and stacking preserve each predicate,
- or define a cost-annotated semantics, for example allocation events in `Lir.eval` and
  `ByteEval`, and carry it through the existing simulations.

Then a capstone must consume the result.

---

## C. IxCC x86 encoders and machine-model seams

### Answers
1. **Encoders and decoders.**
   - `Op.rows` (`IxCC/IxCC/X86/Table/Rows.lean:1500-1600`) has 345 rows. They include SSE2
     (`movdqu`, `paddq`, `pshufd`, `movq`, …), SSSE3 `pshufb`, `popcnt`, AES-NI, `pclmulqdq`,
     BMI2 VEX (`rorx`, `shlx`, `shrx`, `sarx`, `mulx`), ADX (`adcx`, `adox`), `lzcnt`,
     `tzcnt`, `idiv`, `cdq` and `cqo`.
   - `row_decode` (`X86/EncodeForms.lean:728`) quantifies over every row in `Op.rows`,
     including the VEX branch (:732). The table facts `table_injective`, `table_reachable`,
     `table_shaped` and `table_bounded` are `decide` over the whole table
     (`X86/Table/Index.lean:139-151`).
   - Execution agreement is proved for:
     - linear flag-free rows (`row_execution`, `EncodeExecution.lean:132`);
     - flag chains, including `adc`, `sbb`, `adcx` and `adox` (`chain_execution`, :300);
     - fused pairs (`fused_execution`).
   - Selection is proved for every ISA target (`selectFor_correct`,
     `Xv/Select/Proof/Target.lean:279`).
   - `X86/Avx2/*` has its own round trip (`Avx2/Proof.lean:538`), but nothing outside
     `X86/Avx2` references it, so the compiler does not emit it.
   - Forms with no theorem against an independent semantics: all of them (C-1).
2. **CPUID.** See C-2.
3. **Trusted base.** It is listed in `IxCC/docs/release-0.5-claim.md` §6 and §8 (:548-590,
   :675-700) and in `trusted-extern-ledger.md:622-1022`:
   - IxCC's own decoder and row semantics;
   - the Linux loader, process and system-call model (`X86.Exe.Process`, `LoadedFile`) and
     the seccomp model;
   - CPU support for every non-base row.

   The allocator and RC runtime are verified code (`Rt.Rc.Procs`), not externs. The shells
   are base-tier by theorem (`X86.Exe.shell_allows_base` and its siblings, `Exe/Isa.lean:19-22`).
4. **Validation of the model.**
   - `check-x86-hardware` runs in CI (`.github/workflows/ixcc.yml:138-160`). It runs every
     non-control row natively, including the BMI2, ADX, AES, `pshufb` and `popcnt` cases
     (`IxCCTests/Scripts/CheckX86Hardware.lean:452-641`), and compares results with
     `ByteEval`. It also requires `llvm-mc` encoding agreement.
   - `check-x86-encoder` compares encodings with objdump.
   - The runners are r7i, r8i, r7a and r8a (`ixcc.yml:42`).
   - The Sail model is mapped by inspection for 288 rows and never executed. 57 rows have no
     mapping (`release-0.5-claim.md:571-576`).

### Findings
- **C-1 (LOW, disclosed).** No row has a theorem against an independent ISA semantics.
  - The typed and byte machines share each row's `sem`. So `row_decode` and `row_execution`
    prove that the encoder and IxCC's decoder agree and that both machines apply the same
    function. They do not prove that the function or the opcode matches the processor
    (`docs/x86-encoded-instructions.md:122-127`).
  - For all 345 rows, hardware faithfulness rests on finite tests.
  - For the 57 rows added beyond the Sail map, it rests on tests alone: BMI2, ADX, SSSE3,
    POPCNT, LZCNT, TZCNT, PCLMUL, AES and the SSE rows.
  - A wrong `sem` or opcode in a rarely exercised operand region, such as `mulx` with
    `lo == hi` (`Rows.lean:1347`), would be accepted by every theorem.
- **C-2 (LOW, latent).** Emitted code has no CPUID gate.
  - `requiredIsaOf` (`Exe/Cert.lean:319-322`) is printed, but `verify-exe` without `--isa`
    admits every tier (`Cli.lean:857-864`).
  - A missing BMI2, ADX, AES or SSSE3 extension gives SIGILL. That fails closed, possibly
    after a correct stdout prefix. Example: a Haswell CPU has BMI2 but not ADX, yet the
    `x86_64-modern` tier lumps them together (`X86/Table/Op.lean:43-58`).
  - `lzcnt` and `tzcnt` execute silently as `bsr` and `bsf` on CPUs without ABM or BMI1, and
    give wrong values with no fault. No selector emits them today: they appear only in table,
    CT and proof files. This repeats A5-ixcc-6 and is still open.
  - Fix: a CPUID prologue in the shell for non-base tiers, or a fence test that keeps
    `lzcnt` and `tzcnt` out of every selector.
- **C-3 (LOW, documentation).**
  - The CPU-feature assumption is in `release-0.5-claim.md:688-690` but not in
    `trusted-extern-ledger.md` or `trusted-externs.json`, which are meant to be the ledger.
  - `docs/x86-encoded-instructions.md:28-35` still says "288 rows across 34 mnemonics". The
    table has 345 rows.
  - The ledger (:641) says 63,475 hardware cases. `x86-encoded-instructions.md:186` says
    71,407.
  - `IxCC/IxCC/BigNat/LimbOps.lean:78` names `lzcnt` as the intended lowering of `clz64`.
    Taking that path would trigger the C-2 hazard.
- **C-4 (INFO).** The Ring0 PCC module (`IxCC/IxCC/Ring0.lean`) classifies every mnemonic as
  unprivileged. It is not on a CLI path (A5-ixcc-7), so it adds no trust surface.

**Honest claim today.** "Every instruction form the compiler can emit has a kernel-checked
round trip between the emitted bytes and IxCC's own decoder, and agreement between IxCC's
typed and byte machines. Whether IxCC's row semantics match real processors is tested by a
CI hardware differential and by llvm-mc and objdump, not proved. 57 rows have no reference
mapping at all. Executables assume the CPU implements the tier `requires:` names, and do not
check it."

**Needed for a theorem-backed claim.**
- Execute and prove agreement with the pinned Sail model (step S2) for every emitted row,
  first for the 57 unmapped rows.
- Add a CPUID check to the shell for non-base tiers, with a theorem that a missing feature
  leads to a reported exit.
- Record the CPU-feature assumption in the trusted-extern ledger.

---

## Coverage

**Read:**
- AGENTS.md §2; REPORT.md ("Checked", "Not covered"); R17 §3; reviewers R4, A5 (A5-6, A5-7),
  R2-4 and R7 Task 3.
- `Ix/Cli/{StarkShrinker,FormalAggregate (1230-1420),BatchVerifier (300-570),CompressCmd,Options}.lean`.
- `Ix/Cert/MultiStark/OuterZkSound.lean`, `OuterSound.lean:285-300`,
  `ProgramBridge/OuterTiling2Sound.lean` (zk statements), `IxVMBridge/AdaptZk.lean` (header).
- `tools/formal-aiur.keys`; `docs/{security,claims,cli}.md` (zk lines).
- CF: `P3/ByteZkObligations.lean` (header and instances), `Exec/Zk/V6ZkHvzk.lean`
  (:220-300, :1165-1345), `multi-stark/src/p3_adapter/zk.rs:24-181`.
- `IxCC/IxCC/Recheck/{DefAsserts (header, 1850-1930),UnboxedCheck (header)}.lean`,
  `Own/Plain/{CopyGate,Proof/InPlace}.lean` (headers), `Own/Plain/Proof/SmallInline.lean`
  (gate quantification), `Rt/Rc/Gen/Proof/InPlace.lean` (header), `Exe/Cert.lean:315-346`,
  `:505-590`, `:669-730`, `Exe/Isa.lean`, `Cli.lean:855-885`.
- `IxCK/Ixon/Types/Modes.lean:365-395`, `Ix/SemanticContract.lean:170-200`,
  `Ix/IxVM/Refinement/Claim.lean:475-495`.
- `IxCC/X86/Table/{Op,Rows}.lean` (mnemonics, tiers, rows), `EncodeForms.lean:720-745`,
  `EncodeExecution.lean`, `Avx2/Proof.lean` (theorem list), `Xv/Select/{Driver:181-195,Proof/Target:260-300}`.
- `IxCC/docs/{x86-encoded-instructions,annotations,release-0.5-claim §6-§8}.md`,
  `trusted-extern-ledger.md:622-700` plus a grep of the rest; `CheckX86Hardware.lean` (grep);
  `.github/workflows/ixcc.yml:42,138-160`.

**Not covered:**
- Proof bodies of every lemma cited.
- `Xv/Stacking`, LoopXmm and TailStack proofs line by line.
- `X86/Exe/Process/*` (the process and syscall model) and the seccomp model.
- The `checkNoAlloc` and `StackWitness` proofs; `checkMidNoUnsafeInline`; `checkFirInline`.
- `Encode.lean` REX/VEX byte construction line by line. It is covered generically by
  `row_decode`, but I did not check that against the SDM.
- The shipped outer zk circuits' actual log heights (needed to settle A-1).
- `blindingOk_of_closed_query_budget`.
- The X86/Ct constant-time leakage claims. They are a separate privacy-type claim and were
  not in scope.
