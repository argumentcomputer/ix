# A5-ixcc: IxCC certified Ixon -> x86-64 compiler, EP1 ELF / Route D, trust boundary

Tree: `/home/sam/repos/ix.audit-694` at `3772dda3b` (PR 694, `jcb/ixcc`). Read-only review: no builds and no runs. Every conclusion comes from reading source, docs, scripts and workflows.

## Findings

### A5-ixcc-1 — `--nat-cells` grounded (Mode 0x03) accepts a trap-allowing shape cert and runs no trap-free decision; it is still labelled "grounded" and "full soundness"
- **Severity:** Medium. DOC-MISMATCH.
- **Confidence:** confirmed (code path and theorem hypotheses read; not executed).
- **Locations:**
  - `/home/sam/repos/ix.audit-694/IxCC/IxCC/Exe/Cert/CellsGrounded.lean:439-443`: `isScalarShape := SrcShape.certOk …`, then `requireB (isScalarShape || SrcShape.certOkT art.src sc)`. The file contains no `trapFree*` call: `rg -i 'trapFree|noTrap'` finds no match.
  - `/home/sam/repos/ix.audit-694/IxCC/IxCC/Cli.lean:2055-2062`: the producer falls back to `SrcShape.Produce.produceAllT` (trap-allowing) whenever the scalar shape, root, bool-enum or entries checks fail.
  - `/home/sam/repos/ix.audit-694/IxCC/IxCC/Cli.lean:2185-2186` (verify-exe) and `:2633` (compile) print `certification: grounded (counted-cells …)`.
  - `/home/sam/repos/ix.audit-694/IxCC/IxCCCorrect/CellsGroundedSound.lean:1054` (`cellsGrounded_shipped_sound`) requires `hscalar : vg.isScalarShape = true`.
  - `/home/sam/repos/ix.audit-694/IxCC/IxCCCorrect/CellsGroundedSound.lean:1086` (`cellsGrounded_shipped_sound_shapeT`), together with `:651-653` and `:985`, takes an undischarged hypothesis `hnoTrap : ∀ addr c ∈ roots, ∀ ns, ∀ fuel, Src.run … ≠ .trap`.
  - Docs:
    - `/home/sam/repos/ix.audit-694/IxCC/docs/release-0.5-claim.md:53-63` says "The grounded level is trap-free … every grounded `--embed-cert` executable meets".
    - The same file at `:422` says "At the grounded level both routes are trap-free".
    - The same file at `:507` says `--nat-cells` grounded has "full `IxCCCorrect.CellsShipped` … soundness".
- **What is wrong:** On the counted-cells route, a program whose roots fail the scalar shape check still gets a Mode 0x03 trailer that is verified and printed as "grounded". Nothing decides that the source never traps. The only theorem for this case is conditional on `hnoTrap`, and nothing in the checker establishes it.
- **Scenario:** Take a `--nat-cells` program using arrays, where a root can reach `.trap`, for example an out-of-range `Array.get!`-style panic or an `unreachable` branch.
  - `ixcc compile --nat-cells --exe --embed-cert` produces a `produceAllT` cert.
  - `verify-exe --nat-cells` exits 0 and prints "certification: grounded".
  - The relying party reads "grounded" as `GroundedShipped`/`NeverTraps`, per §1 of the claim doc, but neither holds.
  - The executable can still report a trap. This is not a wrong answer: NeverStuck still holds, so this is not a functional-correctness hole. It is a level/label overclaim on the default level.
- **Refutation attempts:**
  - Searched CellsGrounded.lean for any trap-free decision, and searched for a scalar-only gate in `Cli.lean` `verifyPlan`. There is none: the mode 0x03 branch accepts whatever `verifyCellsExeBytesGrounded` accepts.
  - Checked whether `groundCheck`, `groundNatEntries` or `shapeRootB` imply no-trap. They do not: the `_shapeT` theorem still needs `hnoTrap`.
  - The `--stdin` and array routes outside cells do run `trapFreeZ`/`trapFreeRcF` (`IxCC/Check.lean` `groundedFor`). The gap is specific to cells.
- **Fix direction:** Do one of the following:
  - run `trapFreeOn`/`trapFreeRcF`-style decisions inside `verifyCellsExeBytesGrounded` and discharge `hnoTrap` from them;
  - refuse `certOkT` at the grounded level on the cells route;
  - record a trap-allowing bit and print "grounded, trap-allowing".

  Then fix release-claim §1, line 422 and line 507. Line 507 also names the nonexistent `Exe.Cert.CellsGrounded.verifyCellsGroundedExe`; the function is `verifyCellsExeBytesGrounded`.

### A5-ixcc-2 — The EP1 ELF and its Route D theorem bind neither the claims words nor the inner VK digest, and the shipped relying-party tooling copies both from the prover's envelope without checking them
- **Severity:** Medium. DOC-MISMATCH: the docs mention only the "claim commitment".
- **Confidence:** plausible. The code path is confirmed. Whether the outer circuit itself fixes the inner VK was not verified.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/Scripts/Ep1/MakeEp1Frame.lean` does the following:
    - builds `claims = [1,0] ++ digestWords innerVk ++ digestWords claimDigest`;
    - reads `innerVk` from header bytes 70..102 and `claimDigest` from bytes 102..134;
    - checks only the shrinker-key digest and the BLAKE3 of the key;
    - its docstring says "Comparing the two header digests with the statement you mean is the caller's job".
  - `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/OuterCompiledPinned.lean` (`verifyEp1*Pinned`): the only checks on the claims are `claims.size ≤ 4` and each ≤ 64 words.
  - `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/OuterCompiledPinnedSound.lean:197-324`: the conclusion is stated for the claims bytes present in the frame.
  - `/home/sam/repos/ix.audit-694/Scripts/Ep1/accept.sh` checks only exit status 0 and stdout `#1\n`.
  - By contrast, `/home/sam/repos/ix.audit-694/Ix/Cli/StarkShrinker.lean:337-370` (`ix verify`) takes `expectedInnerVkDigest` and `expectedClaimDigest` and enforces both.
  - The docs say only "the consumer still binds the public claim commitment": `docs/claims.md:316`, `docs/security.md:124`, and `Scripts/VerifyEp1Elf.sh` "Bind the intended public claims independently".
- **What is wrong:** An ELF accept means "this frame's outer proof verifies against the pinned outer VK for the claims words in the frame". It does not say which inner program (innerVk) or which statement (claimDigest) was proven. The shipped path is MakeEp1Frame, then the ELF, then accept.sh. On that path both values come from the prover-supplied envelope, and no tool compares them against an expected pair. The main `ix verify` path has that comparison; the ELF path has no counterpart.
- **Scenario:** A relying party follows the shipped scripts on an envelope the prover sent.
  - The prover submits a valid proof for a different inner key or claim.
  - The frame builder copies those digests, and the ELF accepts.
  - The relying party believes the intended statement was proven.
  - The docs warn about the claim digest, but not about innerVk, and they supply no helper.
- **Refutation attempts:**
  - Checked whether `outerKeyCheck` or the pinned outer VK fixes innerVk. I could not establish this from the code read: `outerKeyCheck` (evaluated by `ep1-pinned-keys`) concerns the outer key's fixed columns. If the outer circuit hard-wires the inner VK, the innerVk half is moot. That would need confirmation from the multi-STARK owner.
  - `decodeEp1Frame` requires exact EOF, so trailing bytes cannot smuggle anything in. The claims, however, are free.
- **Fix direction:**
  - Give MakeEp1Frame an `--expect-inner-vk` / `--expect-claim` pair, mirroring `ix verify`, and refuse a mismatch.
  - Alternatively, pin the expected claims words in the ELF target.
  - State in ep1-bridge.md and security.md that both the inner VK and the claim digest are unbound by the ELF.

### A5-ixcc-3 — `verify-exe --nat-cells` on a non-0x03 file silently drops to replay-only and exits 0 under the default (grounded) level
- **Severity:** Low. DOC-MISMATCH.
- **Confidence:** confirmed.
- **Locations:** `/home/sam/repos/ix.audit-694/IxCC/IxCC/Cli.lean:2193-2246`.
  - Only `o.certLevelExplicit && effectiveCertLevel == .grounded` refuses (2193-2195).
  - Otherwise the replay-only cells verify runs and prints `certification: replay-only (counted-cells …)` at 2241.
  - `--expect-*` is a usage error on that branch.
  - The docs say verify-exe "defaults to `--grounded`" and is "never below the level asked for": the reviewer guide and `Check.verifyExeBytesCertified`'s contract.
- **What is wrong:** The default level is grounded, yet a run without the explicit flag accepts at replay-only with exit 0. A script that checks only the exit code gets a weaker guarantee than the default promises.
- **Scenario:** CI runs `verify-exe --nat-cells foo.exe` on a mode-01 file and gates on `$? == 0`.
- **Refutation attempts:** The output line is honest ("replay-only"), so this is a usability and contract issue, not a silent overclaim in the output text.
- **Fix direction:** Apply the same refusal when the level is implicit. Alternatively, require `--replay-only` to be explicit for that branch.

### A5-ixcc-4 — EP1 Route D pins are checked in CI only nightly, and only for compact and balanced; tiling2 has no CI, and the ELF digest check is opt-in
- **Severity:** Low. DISCLOSED in part.
- **Confidence:** confirmed.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/.github/workflows/nightly.yml:247-299` runs VerifyEp1Elf with `--check-digest`, compact and balanced only.
  - The pins are hard-coded in `/home/sam/repos/ix.audit-694/Scripts/VerifyEp1Elf.sh:120-167`.
  - `ep1-pinned-keys` (outerKeyCheck) runs in `ci.yml:1697-1702` and nightly.
  - For tiling2 the script itself says "the fixed-root hypothesis is evaluated by no run".
- **What is wrong:** A PR that changes the verifier, the pinned theorem env or the compiler can break the EP1 pins (target, env_root, thm_digest, spec, ELF digest) without failing PR CI. Breakage is caught at the next nightly run at the earliest, and never for tiling2. The pins live in a shell script, and only that script and the nightly job check them.
- **Refutation attempts:** I looked for a PR-path invocation of VerifyEp1Elf in ci.yml and ixcc.yml and found none.
- **Fix direction:**
  - Run at least the compact profile on PRs that touch `Ix/Cert/MultiStark/**`, `IxCC/**` or `Scripts/Ep1/**`.
  - Move the pins into a checked data file referenced by the ledger.
  - Add tiling2, or mark it unsupported in the docs.

### A5-ixcc-5 — Stale and incorrect EP1 and claim documentation
- **Severity:** Info. DOC-MISMATCH.
- **Confidence:** confirmed.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/IxCC/docs/ep1-bridge.md:67-76` names the balanced target `verifyEp1BalancedCompiled`, which "reads its key from the input frame". The script uses the pinned `verifyEp1BalancedPinned`, which checks BLAKE3(vk) against a pin. The digest table there differs from `Scripts/Ep1/elf-digests.txt`.
  - `/home/sam/repos/ix.audit-694/IxCC/docs/release-0.5-claim.md:507` names a nonexistent verifier function (see A5-ixcc-1).
  - `/home/sam/repos/ix.audit-694/IxCC/docs/certification-design.md` lists the `--exe` shell driver as "Assumed", while `plain_shell_sound` exists. This may be stale.
- **Fix direction:** Regenerate the tables from the pinned data and fix the names.

### A5-ixcc-6 — No CPUID gate in `--isa modern` executables
- **Severity:** Info. DISCLOSED (§9).
- **Confidence:** confirmed.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/IxCC/IxCC/Xv/Select/IsaTarget.lean`.
  - `/home/sam/repos/ix.audit-694/IxCC/IxCC/X86/Table/Rows.lean:1658-1673` (`Op.isaTier`).
- **What is wrong:** On a CPU without BMI2, ADX or AES, the binary dies with #UD/SIGILL, and accept.sh-style consumers treat that as a reject, i.e. fail-closed.
- **Residual hazard:** lzcnt/tzcnt silently decode as bsr/bsf on pre-ABM CPUs and give wrong answers, not a fault. Rows for them exist, but no production selector emits `lzcntRM`/`tzcntRM`/`popcntRM` today. This is safe now, and only a latent hazard if a selector starts emitting them.
- **Fix direction:** Emit a CPUID prologue for non-base tiers, or keep lzcnt/tzcnt out of the selectable set with a fence test.

### A5-ixcc-7 — The "hardening" modules are not on any CLI path
- **Severity:** Info. DISCLOSED (§5 disclaims them).
- **Confidence:** confirmed.
- **Detail:**
  - `IxCC/Secret.lean`, `IxCC/Target/VerifyOnly.lean`, `IxCC/X86/Ct/Zeroize.lean` and `IxCC/X86/Exe/NetShell.lean` are imported only by tests and fences.
  - `IxCC/Recheck/BinaryCert.lean` uses an FNV-1a checksum, which is not a cryptographic binding. It is imported only by VerifyOnly and proofs, so it does not weaken the shipped trailer, which uses whole-image equality plus BLAKE3 elfHash.
  - `IsaTier` is live (the ISA requirement check in verify-exe).
  - DefAsserts is live (inside `replayRouteCert`).
- **Fix direction:** None needed for 0.5. Do not cite these modules as shipped hardening.

## Boundary assumptions

These are the trusted assumptions behind an IxCC accept:
- The Lean kernel and compiler run the checker faithfully.
- The checker binary is built from the reviewed tree (the build graph and ledger are checked in CI).
- The x86 model in `IxCC/X86/Table/*` matches the CPU on the emitted subset. There is no Sail or hardware differential (release §6).
- The Linux loader and syscall ABI behave as modelled (`Abi.sysAllowed`).
- An IxCK `SetTheory` model exists. Kernel meaning is vacuous otherwise (disclosed).
- The relying party pins `--expect-target` and `--expect-env`. Without them, verify-exe accepts any self-consistent file (release §8, disclosed); it prints warnings.
- For EP1, the relying party binds innerVk and claimDigest independently (see A5-ixcc-2) and trusts the pins hard-coded in `Scripts/VerifyEp1Elf.sh`.
- The unauthenticated `rootNames` are used only for selection. Binding comes from root == target and `groundOkB`'s `addr = target`.

## Verified sound

- **Whole-image binding.**
  - `checkTrailer core payload image` is `attachTrailer core payload == image`, checked by strict SHT layout, the 0xCC sled and exact EOF (`/home/sam/repos/ix.audit-694/IxCC/IxCC/X86/Exe/Cert.lean:193-267`).
  - The core is rebuilt from the replayed artifact (`rebuildExpectedCore`).
  - `blake3Pure object == claim.elfHash` is checked (`/home/sam/repos/ix.audit-694/IxCC/IxCC/Exe/Cert.lean:731-774`).
  - verify-exe therefore binds the whole ELF.
- **Environment binding.**
  - `inp.env.root == claim.env` and `bindingAddress == claim.roleTable` are enforced.
  - Unbound environments are refused (Accept.lean 343/394).
  - External `--closure` and equations must equal the embedded copies (`resolveEnvBytes`/`resolveEqBytes`, Exe/Cert.lean:356-376).
- **Levels and parameters.**
  - `verifyExeBytesCertified minLevel` refuses a file whose recorded level is lower.
  - Trailer params must equal the replay params.
  - Mode 02 with non-empty proofBytes is refused.
  - avx512 is refused with embedded certs, except for nat-cells (Cli.lean:614).
  - `--machine` is refused at grounded.
- **Default grounded theorem.** `correctGroundedShipped_of_verifyExeBytesGrounded` and its `…GroundedBytes` (stdin) variant give `LayoutIs ∧ Tier1/Tier1Stdin ∧ Tier2`. Their axioms are only `propext`, `Classical.choice` and `Quot.sound`, as fenced by `#guard_msgs` (`/home/sam/repos/ix.audit-694/IxCC/IxCCCorrect/VerifySoundShipped.lean:1002, 2087-2114`).
- **Grounded scalar, array and stdin routes run the trap-free decisions** (`IxCC/Check.lean` `groundedFor`). The compile-time status lines distinguish "kernel-checked source, output unproved" from object-backed grounded (Cli.lean:1822-1859).
- **Route D.**
  - `Ep1Bridge/Shipped.verify` runs the grounded stdin verifier and checks the theorem digest, the statement shape `∀ x:ByteArray, f x = true → body`, the pins for target/env/result enum, and `argK = ByteArray`.
  - `verify_sound` concludes `body stdin` in every model only from exit 0 with stdout `#1\n`, args = [] and EndOfInput. That is a run of the checker as hypothesis, as claimed.
  - `decodeEp1Frame` requires exact EOF.
  - The ELF checks BLAKE3(vk) against the pinned digest before verifying.
  - accept.sh treats any non-zero exit or signal as a reject.
- **Trusted externs.**
  - `IxCC/docs/trusted-externs.json` has `native_interfaces: []`.
  - Its 6 `@[csimp]` entries are proven equalities.
  - A hygiene scan of production IxCC directories found no `sorry`, `native_decide`, `implemented_by`, `extern` or `unsafe`.
  - `partial` appears only in tests, tools and the `Tools/Check.lean` walker.
  - `ixcc.yml` enforces nix checks == ledger `required_checks`, `check-build-graph` and `check-trusted-externs --hygiene --linked`, with fail aggregation. The ledger pins the CI workflow files themselves (TrustLedger.lean:449-481).
- **x86 model spot checks.**
  - `div`/`idiv` raise #DE on zero and overflow.
  - Shift counts are masked.
  - Count-0 flags become `{}`, which is conservative.
  - Branching on undefined flags faults rather than guessing.
- **Opt validation.** The `--opt` Lir validator `checkProgramWithPlan` has a simulation proof. Plan inference is untrusted. `runOpt_sound` lives in `Recheck/OptReplay.lean:506`.
- **IxCCTranslate (Q7).** `Scripts/VerifyIxvmTranslateClosure.sh` does the following:
  - regenerates the IxVM-verify closure;
  - kernel-checks `All.lean` and `RootUse.lean` with warnings as errors and `#print axioms` fences over every root in `CompiledIxVMClosureManifest.roots`;
  - runs `CheckAll` (`agrees`, `root_arity_9`, `front_ctors_ok`, `translator_binding_ok`).

  It runs on PRs in the ci.yml ixcc-aiur job (~1975-2027), and `cmp` asserts that it is about the same `.ixe` and equations as the pin gate. It establishes `CD3RootAgreement`: the compiled closure's `Fir.run` agrees with the Lean `IxVM.verify` on the encoded params. This is a closure-translation fact for the Aiur verifier, not part of the ixcc CLI trust path.

## Coverage

- **Read in depth:**
  - release-0.5-claim, certification-design (link table), reviewer-guide, annotations, ep1-bridge;
  - `Check.lean`, `Exe/Cert.lean` (core, envelope, resolve), `X86/Exe/Cert.lean` (trailer);
  - `Cli.lean` (options validation, compileCore, defaultPlan, cells compile and verify, verifyPlan, status lines);
  - `Exe/Cert/CellsGrounded.lean`, `CellsGroundedSound.lean` (hypotheses), `Tiers.lean`, `Ground/Pipeline.lean` (groundOkB);
  - `Ep1Bridge/Shipped.lean`, `tools/VerifyRouteD.lean`, `Scripts/VerifyEp1Elf.sh`, `Scripts/Ep1/*`;
  - `OuterCompiledPinned{,Sound}.lean` (statement only);
  - trusted-externs ledger, TrustLedger integrity, `ixcc.yml`, the relevant parts of `ci.yml` and `nightly.yml`;
  - X86 Rows and Op (div, shift, flags, isaTier), IsaTarget, the hardening modules (imports only).
- **Q1 pass table** (from certification-design, spot-checked):

  | Component | Status |
  | --- | --- |
  | Claim bytes and ingress | ran (kernel acceptance) |
  | Unfolding table, lazification | syntactic only |
  | Relevance | structural (`SortAgree` unproved) |
  | SrcEval ↔ kernel | absent at shaped/replay-only (S6/S8 open); replaced at grounded by `groundShapeCheck*` |
  | Erasure through layout (middle end, Fir, Own, Cfg, Lir, selection, allocation, layout) | proved via replay theorems |
  | `--opt` Lir | validated with proof |
  | Encoder, streams, ELF | proved |
  | Machine and loader | assumed |
  | x86 model fidelity | assumed, no differential |
  | `checkFirInline` provenance | counts only (disclosed) |
  | `FirOpt` stub provenance | unproved (disclosed) |

- **Not read or not verified:**
  - individual pass proofs (Fir, Own, Cfg/Rc, Lir, Xv/Select/Alloc) beyond their top-level statements;
  - RC/ownership internals (Rt/Rc, Cfg/Rc/Physical, ArrayNative). For Q3 I relied on the `RcReplay.sound` / `writtenHonoured` / DefAsserts statements and on release §3: heap and stack exhaustion is a reported resource exit; Tier1 allows a stdout prefix on non-zero exit;
  - BigNat/NatLib cells semantics; IxMP; Ring0; IxCCGrounding internals; the X86 decoder and encoder proofs;
  - whether the outer multi-STARK circuit fixes innerVk (affects A5-ixcc-2);
  - the actual output of any run (no execution);
  - the `defaultPlan?` path's embed verify was read (it calls `verifyExeBytesCertified`), but its non-embed `--exe` path has no end-to-end claim (labelled "none carried").
