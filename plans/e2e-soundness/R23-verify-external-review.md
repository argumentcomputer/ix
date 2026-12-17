# R23: checking the external review's factual claims

Trees: `ix.e2e-soundness` at `29e4825e0` (E), `ix.sb-ixcc-unify` at `ffc2f3670` (U). Read-only. Line numbers below refer to E unless marked U. One side effect to report: `git merge-tree --write-tree` wrote loose objects into the shared object store. It moved no refs.

## A. Branches

**A1: PARTLY.**
- Merge base of E and U: `fe7a3d74f`. U has the trap-freedom work, but as `ba019fb12`, a rebase of `eb96327d4`. The patch-ids differ. The diffs match except that `ba019fb12` drops the `IxCC/docs/trusted-externs.json` hunk (12 files changed vs 11).
- `eb96327d4` sits alone on `ed26ff03c`, 10 commits before `fe7a3d74f`. It is reachable only from `sb/mode03-trap-free`, `sb/ixcc-unify-compile` and `sb/ixcc-unify-pre-rebase`.
- `7a34b9e45` ports only the IxCC half of `cf8f56bf3`: `Cli.lean` is identical and `CellsGrounded.lean` differs only in its docstring. It does not port the `Ix/Cli/ClaimPolicy.lean` `--allow-custom-binding` fix (`bindingEffective`), the `BatchVerifier.lean` notice, or the `docs/security.md` change.
- `sb/fix-ixvm-c-c1` = `cf8f56bf3`, an ancestor of E (E~5).

Commits unique to E since the merge base:
- `1f109ec44` C1 channel-7 fix
- `05f10abcd` H1/M1-M9
- `cf8f56bf3` Mode 0x03 parity and L1/L6/L8/L10
- `bc0bd5f31`, `2d8ec6b8a`, `fcd722b1a` AGENTS docs
- `bd5dc3815` decoded-singleton key provenance
- `29e4825e0` deletion of the unused verifier copies

Commits unique to U since the merge base:
- `9d0401289` IxCK-x86 `--nat-cells`
- `ceb6e9d6c` CI timeouts
- `ba019fb12` trap-freedom
- `5628a10ed` small-Nat overhead
- `b08ec5887` `--nat-cells` compile time
- `7a34b9e45` hardening port
- `ffc2f3670` Lir.Opt unrolling

**Conflict surface.** 44 files changed on each side. Four files changed on both: `IxCC/IxCC/Cli.lean` (auto-merges), and `IxCC/IxCC/Exe/Cert/CellsGrounded.lean`, `IxCC/docs/release-0.5-claim.md`, `IxCC/docs/trusted-externs.json` (all three CONFLICT in `merge-tree`).

**A2: REFUTED as stated; nothing in U records the intent.**
- No doc, TODO or code in U retires Modes 0x01/0x02. Mode 0x03 is opt-in (`--nat-cells`, default false, U `Cli.lean:305`) and refuses `--stdin` (U `Cli.lean:620`, `:657`).
- `-o`: branch `sb/ixcc-unify-obj` (`03d4a595d`) adds proved direct-object gates (`Compile/CellsDirect.lean`, `IxCCCorrect/CellsExtDirect*.lean`, 2,080 lines). They are not wired into `Cli.lean`.
- `--stdin`: uncommitted work in the `ix.sb-ixcc-unify-stdin` worktree (`X86/Exe/CellsBytes*`, `Recheck/Rc/CellsBytes*`, about 3.9k lines, no `sorry`).
- Route D on Mode 0x03: nothing in any of the three.

**A3: CONFIRMED.**
- `Shipped.lean:204` calls `verifyExeBytesGroundedBytes`, which takes Mode 0x01/0x02 only (`CertShaped.lean:451-476`; `Exe/Cert.lean:669-703`).
- The build step is `ixcc compile --exe --stdin --rc on --opt --embed-cert` (`Scripts/VerifyEp1Elf.lean:388-393`).
- To build through Mode 0x03 you would need:
  - (a) `--nat-cells` accepting `--stdin`, i.e. the U-stdin work;
  - (b) a Mode 0x03 stdin verifier that returns `abi.convention = .stdinBytes` / `abi.result = .enum`;
  - (c) a Mode 0x03 analogue of `correctGroundedShippedStdin_reading` for `Shipped.verify_sound` to use;
  - (d) `Shipped.verify` and the `VerifyEp1Elf` build args switched over, and the ELF digests and Route D pins re-derived.

## B. Recursion assumption

**Statements: CONFIRMED.**
- `childKnowledge_iff_extraction` (`RecursionPcd.lean:357-366`): under `hne` (the class is non-empty), `ChildKnowledgeAfter … κ ↔ ChildExtractionAfter … κ ∧ AcceptedSound R Leaf Holds Witnessed`.
- `childKnowledge_satisfiable_iff` (`:394-402`): under `hne`, `(∃ κ, ChildKnowledgeAfter …) ↔ AcceptedSound …`.

**MultiStarkAggrPcd factoring: PARTLY.** `:1205-1308` adds bridge lemmas; it does not restate the capstones.
- `parametric_acceptedSound_max` proves only the leaf half of `AcceptedSound`, and only at `MAX_BATCH_ROWS`. The inner-node half is the hypothesis `AggregateExecutionRelFor`.
- `parametric_childKnowledge_of_extraction_max` rebuilds `ChildKnowledgeAfter` from that.
- 77 theorems under `IxCCAiur/Compression/Refine/EndToEnd` (plus `WireBridge/StrictGap.lean`) still take `ChildKnowledgeAfter` directly. That is 35 in `CompiledIxVMOuterE2E`, 18 in `FrontendTiling2E2E`, 10 in `FrontendOuterE2E`, and the rest in `CompiledIxVMAggrE2E`, `StreamDriverFixedE2E`, `CompiledPcd`, `*Extract`, `CompiledIxVMAggrEntryE2E` and `LadderExtractE2E`.
- None of them takes `ChildExtractionAfter`. The CLI names this hypothesis in its output (`ClaimPolicy.lean:552,601`; `BatchVerifier.lean:457`).

**Why the assumption is needed.** `not_inCircuitHashesAreOracleQueries` (`Recursion.lean:348`) shows that "in-circuit hashes are oracle queries" fails as soon as a circuit table holds an evaluation the oracle was never asked for (δ 0 ≥ 1). Children verified with a concrete in-circuit hash therefore cannot be reduced to the ROM.

**"Always satisfiable at error 1": CONFIRMED but misleading.**
- `childExtraction_one` (`:372-379`) holds at κ = 1.
- `not_childExtraction_leafChild` (`RecursionPcdDepth.lean:229`) refutes it at every κ 0 0 < 1, so it is not free at any useful error.
- Adversary class: an arbitrary `Class`. The extractor exists per adversary, with no efficiency bound.
- Depth loss: `κ₀ Q + Σ_{k<d} κ k Q` (`prob_leaves_not_holds_le`, `:215-228`), linear in depth.

## C. Verifier flags

**Pinned: CONFIRMED, with escape hatches.**
- With a committed `ixvm-c` pin, the VK and entry must equal it (`FormalKeys.lean:427-434`).
- The embedded `tools/ixvm-c.pin.json` is authenticated (`FormalAiur.lean:2928-2931`).
- Escape hatches: `--dev-keys` (only together with an explicit custom IxVM, `FormalAiur.lean:1013-1014`), `--allow-uncertified-ixvm`, and an external pin authenticated by a user-supplied `--ixvm-compiled-pin-digest`. The last one can change the pin's metadata (row cap, fuel) but not the VK.
- `--aggr-vk` uses `loadPinnedVk` and `pinnedAllowedFor*` (`FormalAggregate.lean:257-315`).

**"No Rust FFI": PARTLY.** No Rust STARK verifier runs (`BatchVerifier.lean:211-226`; `VerifyCmd.lean:241`). But Rust code is still reached:
- Rust BLAKE3 (`Address.blake3` → `Blake3.Rust` `@[extern rs_blake3_*]`, `Ix/Address.lean:45`) computes:
  - the claim digest the proof is checked against (`PureStarkVerifier.lean:81`);
  - the key and pin digests (`FormalKeys.lean:282`);
  - the store-object check (`Aggr/Verification.lean:17`).
- `rs_stark_key_validate_v6` (`ClaimPolicy.lean:908`) runs on `--dynamic-claim` unless the pure aggregation path is selected (`:954`).
- `consumerKeyCheck` does not run on this path.

This is the only path with no Rust verifier. It is not free of FFI.

**Producer flags:**
- zk: `--mode stark-zk` on `ix compress` / `ix prove --compress` (`Options.lean:124`, default `stark`). The verifier has no `--zk` flag; it reads zk from the envelope (`VerifyCmd.lean:343`).
- IxVM-A: `--backend ixvm-a` on every command (`Options.lean:76`).
- ElabClaim: `ix prove elab`; verify with `--allow-elab-claim` or `--elab-proof`.
- eval/reveal/contains: `ix claim eval|reveal|contains` (`ClaimCmd.lean:137,399,432`); verify with `--allow-{eval,reveal,contains}-claim`.

**`--binding-proof`: not required.**
- The prover amortizes it automatically from 2 shards on IxVM-C (`FormalAggregate.lean:850-853`, `867-893`), and a cached proof is verified again before reuse.
- Without a binding proof it refuses only when it cannot amortize (`:944-954`).
- `ix verify --aggregate` rejects the flag (`:1466-1468`).

## D. Four-hop chain

**D1: CONFIRMED, no check.**
- `verify_root` (`StarkShrinkNarrow.lean:170-185`) hashes `key_digest_outputs` and deserialises `key_values`.
- What binds the two:
  - both tables are generated from the same `key` (`source`, `:214-227`);
  - they are fixed tables committed in the hop key, which is pinned by digest in `hop_pins`;
  - the theorems are stated for `FixedHopKey.program predKey` (`OuterTiling2Sound.lean:1679+`).
- There is no host-side check.
- The link between the commitment and the honest tables is the fixed-root hypothesis, which for tiling2 "is evaluated by no run" (`VerifyEp1Elf.lean:415`).

**D2: PARTLY.**
- Key bytes for hops 1-3 are not committed; `tools/ep1-tiling2` holds only the six terminal `.vk`.
- `Scripts/CheckEp1Tiling2PinnedKeys.lean` exists, but `lakefile.lean` has no `ep1-tiling2-pinned-keys` target.
- The hop-1 key is derived in Lean and checked by `lake exe wide-hop-pins` (`lakefile:617-621`).

**D3: CONFIRMED.**
- Hop 1 is `MultiStark.compressWrapProgram`, built on `Source.pcs` (binary; `Program.lean:40-51`).
- Hops 2-4 are `FixedHopKey.program`, built on `Source.pcsMultiArity` (`StarkShrinkNarrow.lean:59-67,239`).

**D4: CONFIRMED.** The circuit's reader is `IxonWire.parseWConstantWithRefs` (`IxCCAiur/IxVM/IxonWire.lean:2455`, used by `PureVerify`). Making it strict changes `ixvm-c`, which in turn rotates `aggregation-c`.

## E. Route D / EP1 boundary

- **E1: CONFIRMED** (`Shipped.lean:54`, `188`; `:226` is `[35,49,10]` = `#1\n`).
- **E2: CONFIRMED, with corrected lines.**
  - `VerifyRouteD.lean:24-29` exits 0 after printing "No executable or ABI was checked".
  - `IX` is read at `VerifyEp1Elf.lean:315` and `B3SUM` at `:348`; `B3SUM` only in derive mode.
  - The digest is scraped from stdout at `:204-209` and `:407`.
  - `Accept.lean:73-77` catches the write/flush failure (`catch _ => pure ()`).
- **E3: PARTLY.** `verifyClosures` decodes `bin` with `decodeAnonymousEnv` defaults (16 MiB / 16,384 / 1 MiB, `Env.lean:215-216`) instead of `limits`. The next line, `readEnv env limits` (`Shipped.lean:139`), does apply `limits`. The effect is availability, fail-closed.
- **E4: CONFIRMED** (`CertShaped.lean:345`).
- **E5: CONFIRMED.**
  - Shapes 15 and 16: `Aggregate.lean:68-71`.
  - Validator 5 on cross-binding: `Aggregation.lean:903-909`.
  - Validators 10/11 in `aggr_discharge_eval`: `:1605-1615`.
  - `validator == 4` hardcoded in `aggr_discharge_binding`: `:827`.
- **E6: CONFIRMED.**
  - `Abi.render` writes `#k\n` for constructor k (`Ground/Claim.lean:195-199`), so a reject prints `#0`.
  - `Accept.lean:47-55` treats exit 0 with `#0` as a reject.
  - I inferred the shell's exit status from these two and did not read it in the shell code.

## F. Things claimed to be already done

- **F1: CONFIRMED.**
  - `aggregation-c` embeds the `ixvm-c` VK in its tables (`FixedIxvmKey.lean:891-947`).
  - `--update` refuses to keep a stale `aggregation-c` (`CheckFormalKeys.lean:985-1005`).
  - The `compiled-trace-v1` lines (`formal-aiur.keys:34-39`) and `hop_pins[0]` (the generic wide `CompressWrap`) do not depend on the inner key.
  - The inner key must therefore be bound out of band (`VerifyEp1Elf.lean:419`).
- **F2: PARTLY.**
  - The theorem is about the executed `outerAcceptsStrict true` plus `outerZkKeyCheckPinnedVk` (`OuterZkSound.lean:403-447`, 123.7 bits).
  - It also takes `hT` and `hRoot` (fixed-trace shape and salted root) as offline hypotheses that the verifier does not evaluate.
  - Default `ix compress` is transparent: CONFIRMED (`Options.lean:312`).
- **F3** (`BatchLogDeg23.lean:1150-1226`):
  - Covers: a single direct IxVM-C batch, at 64-bit QROM over the typed ideal sponge, under the runtime LogDeg23 gate. Its hypotheses are `hkey`, `hshape`, `hT`, `Q + Nv + 2NT ≤ 2^64`.
  - Does not cover: concrete BLAKE3; aggregates and recursion (refused, `BatchVerifier.lean:135-143`); shrunk/outer proofs; program semantics.
- **F4: PARTLY.**
  - The handler receives a `Checked` term directly from `verifyAddressed` (`VerifyHostCmd.lean:47-53`), so the `Checked.*` theorems already apply to it.
  - Missing (a): any theorem linking the file bytes to `env` (`Ixon.deEnvVerifiedForVerify`, `:36`).
  - Missing (b): an IO-level statement of the form "exit 0 → ∃ statement, Checked …".
  - Missing (c): a model of the host-side `bindingGate` and of the extra header checks on the V2 path.
- **F5: CONFIRMED.** `ingressHints` calls `accept` (`Produce.lean:120`), which refuses an unbound environment (`Accept.lean:343,393`). In addition, `CellsGrounded.lean:424` requires `bindingAddress == claim.roleTable`.
- **F6: CONFIRMED.** The flag is declared only for `ix legacy verify` (`VerifyCmd.lean:378`). On the release path this case already exits earlier (`VerifyCmd.lean:314`; `FormalAggregate.lean:1497`).

## G. Environment variables

**(i) Soundness overrides:**
- `IX_KEY_CHECK_CACHE`: a cache hit skips the key check (`BatchVerifier.lean:322-330`).
- `IX_TABLE_ADMISSION_CACHE`: an unauthenticated cache file stands in for table admission (`TableAdmission.lean:102`, `114-119`).
- `IX_IXVM_COMPILED_PIN` + `_PIN_DIGEST`: the user supplies a trust anchor that can change the pin's metadata (row cap, fuel) but not the VK, which must still equal the committed one.
- `IX_IXVM_COMPILED_VK_DIGEST`: a trust anchor only when no committed pin exists.
- `IX_IXVM_COMPILED_ARTIFACT` / `IX_AIUR_ARTIFACT`: count as "custom", which enables `--dev-keys`.
- `IX_AGGR_FIXED_IXVM_VK`: selects between two pinned aggregation keys, and with them the route and theorem.
- `IX_AGGR_ARTIFACT`, `IX_VERIFIER_ARTIFACT` (+ `_DIGEST`): artifact selection, admitted against a digest.

**(ii) Operational or content-addressed:**
- `IX_STORE_DIR`: objects are hashed again on read (`Aggr/Verification.lean:17`).
- `IX_TILING2_OUTER_DIR`: files are checked against compiled-in digests (`FormalAggregate.lean:1332-1345`).
- `IX_AIUR_CACHE`: files are content-addressed, and a derived key must match its pin.
- `IX_ROOT`: names the checkout that builds artifacts; same argument as `IX_AIUR_CACHE`.
- `IX_MAX_PROOF_BYTES`: can only cause a refusal.
- `IX_KERNEL_*` (`IxCK/Host/Limits.lean:70+`): can only cause a decline; the theorems hold for all limits.
- `IX_DEFAULT_BINDING_PROOF`: REFUTED as (i). The bytes must hash to the pinned digest, the claim is checked, and the proof is verified (`FormalAiur.lean:2642-2680`).

**`MULTI_STARK_PREPROC_CACHE_DIR`: REFUTED.** It does not exist in the tree.

**Missed by the review:**
- Prover side, all verified downstream: `IX_SHRINK_PROVER_CACHE`, `IX_LAZY_ASSUMED_CACHE`, `AIUR_LANES_CACHE_DIR` (re-verified), `IX_TILING2_BUNDLE_DIR`, `IX_PROVER_EXECUTOR`, `IX_AIUR_CIRCUIT_VERDICT` (execute-only mode).
- Stricter-only switches: `IX_NO_*_CACHE`, `IX_FORMAL_NATIVE`, `IX_WRAP_RUST_CROSS_CHECK`, `IX_REQUIRE_PINNED_IXVM_C`.
- Legacy only: `IX_KZG_SRS*`, `IX_PARAMS_DIR`.

## H. Multi-arity WireBridge: PARTLY present

- Present: `WireBridge/FriFold.lean` (1,042 lines) has the per-query multi-arity fold-chain equivalence (`verifyQueryMulti_foldChainMulti`, arities 2/4/8) and documents where the mirror and CertiFRI differ.
- Absent:
  - `foldScheduleOk` still requires `maxLogArity == 1` (`ShapeChecks.lean:271-274`); `PcsBridge.multiArity_eq_false` (`:69-70`) relies on it;
  - no `canonicalScheduleOk`;
  - no multi-arity `PcsRun` / transcript.
- Only the 4-hop chain depends on it. The 1-hop chain needs only the binary bridge, because hop 1 verifies a binary proof and the terminal outer proof is checked natively by `outerAcceptsStrict`.
