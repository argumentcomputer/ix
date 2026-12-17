# A6-ixccaiur: IxCCAiur compiler and the compiled IxVM (`ixvm-c`) direct backend

Tree: `/home/sam/repos/ix.audit-694` @ `3772dda3b` (read-only). No builds or runs. Arithmetic was done with `perl -Mbigint`.

## Findings

### A6-ixccaiur-1: Frontend (ElabClaim) STARKs are verified by `ix verify`; the paired `--elab-proof` path skips the `--allow-elab-claim` gate
- Severity: Medium (DOC-MISMATCH). Confidence: High.
- Locations:
  - `Ix/Cli/VerifyCmd.lean:156-176` (`verifyStandaloneElabInputs`, gated by `ClaimPolicy.admit`, which requires `--allow-elab-claim`)
  - `Ix/Cli/VerifyCmd.lean:178-205` (`verifyPairedElabProof`)
  - `Ix/Cli/FormalAiur.lean:3343` (`verifyElabProofWrapper`)
  - `Ix/Cli/ClaimPolicy.lean:288-295`
  - `Ix/Cli/ProveElabCmd.lean:197-198`
  - Contradicting docs: `docs/claims.md:66`, `docs/security.md:117`, `docs/security.md:134`
- What is wrong:
  - docs/claims.md says "No shipped verifier accepts an elaboration STARK, and `ix verify` reserves that tag". security.md says no shipped verifier uses a frontend circuit.
  - The code does otherwise:
    - `ix verify` verifies ElabClaim STARKs against the four pinned frontend keys in `tools/formal-aiur.keys`.
    - `ix prove elab` produces them.
    - The paired path `verifyPairedElabProof` (a compiled IxVM proof plus `--elab-proof`) calls `verifyElabProofWrapper` without `ClaimPolicy.admit` for the elab claim. It rejects only `fullCompiler`, then prints `ok: paired elab proof (...) links source X -> output Y`.
- Scenario: a consumer reads the "ok ... links source -> output" line as a certified source-to-environment link. No theorem backs that line:
  - `CertifiedFrontendLinked` is never constructed for a shipped key.
  - The frontend link gate (`FrontendLinkGateSound.frontend_link_gate_parse_single_run`) needs `hBind` and `hRunTrans` for the frontend closure. Nothing in the paired CLI path discharges them.
  - Only the separate "theorem: none" line warns about this.
- Refutation attempts:
  - `ClaimPolicy.theoremLine` does print "theorem: none" for frontend routes. That is a mitigation, but it is weaker than the docs, which say the path does not exist.
  - The standalone path is flag-gated. The paired path is not.
- Fix direction: either update claims.md and security.md to describe the shipped elab-verify paths, or route the paired path through `ClaimPolicy.admit` (require `--allow-elab-claim`) and drop the word "links" from its output.

### A6-ixccaiur-2: Docs state `fuel_erase_min = 2^61` and "unfused, constFold = false"; the shipped build uses 2^62-1, fused, constFold = true, and 2^61 would fail the static fuel check
- Severity: Low (DOC-MISMATCH). Confidence: High.
- Locations:
  - Docs: `IxCCAiur/README.md:87`, `IxCCAiur/README.md:149`, `docs/security.md:110`, `docs/cli.md:83`
  - Docstrings: `IxCCAiur/IxCCAiur/IxVM/CompiledDriverBridge.lean:3569`, `:4067`; `IxCCAiur/IxCCAiur/CompiledEndToEnd.lean:322`, `:355`
  - Shipped values: `tools/ixvm-c.pin.json` (`fuel_erase_min` 4611686018427387903); `ShippedLinkGate.lean` (`fuelEraseMin := 2^62 - 1`; `inlineFuse`/`constFold`/`streamElim := true`); the headline's `hFuel` and `hFold` (`StreamDriverFixedE2E.lean:815`)
- What is wrong:
  - security.md cites `shipped_ixvm_driver_rowCap_2p39_hfuel_2p61_ok` and says fuels are "aligned to 2^61".
  - At the shipped pin dimensions:
    - slope = 7,489,536; slack = 47,127,817,145,569,206.
    - rowCap·slope + slack = 4,164,543,776,469,045,174.
    - That is ≤ 2^62-1 (margin about 4.47e17) but greater than 2^61 (by about 1.86e18).
  - So the shipped configuration is not the one the docs describe. A theorem named "2p61" either applies to a different (unfused) configuration or is stale.
  - Soundness itself is unaffected: the gate and headline pin 2^62-1, and the arithmetic holds.
- Fix direction: update the docs to 2^62-1, fused, constFold = true, and rename or retire the 2p61 theorem references.

### A6-ixccaiur-3: The shipped-link and translator gates rest on native Lean evaluation, not kernel reduction
- Severity: Info (partly DISCLOSED). Confidence: High.
- Locations:
  - `Scripts/CheckIxvmFir.sh` / `.lean` (`ShippedLinkGate.ok`)
  - `Scripts/VerifyIxvmTranslateClosure.sh` (native `ixvm-translate-check-all` from `IxCC/IxCCTranslate/Tools/box/CheckAll.lean.in`)
  - `ShippedLinkGateSound.lean` (`shipped_link_gate_single_run`)
- What it means:
  - The headline's `hFront`, `hLink`, `hb`, `hex`, `hk` and `ok = true`, plus `hBind` and `Manifest.agrees` (which feeds `IxccAll.Facts` for the kernel-checked `verify_run`), are established by running compiled Lean code.
  - The trust base is therefore the Lean compiler/runtime and the `@[csimp]`/`@[implemented_by]` set in the driver's closure. The visible ones are in IxCK and scanned by `IxCC/Tools/SourceScan.lean`. Kernel `decide` is not part of it.
  - The CLI's claim digest uses `Address.blake3` (FFI), while the theorem uses `blake3PureWords`. This is disclosed in `ConsistencyCorollary.lean:66`.
  - The CLI prints "theorem: none" for compiled routes, so nothing is overclaimed at runtime.
- Fix direction: none needed beyond stating the native-eval TCB explicitly next to the headline in docs/claims.md.

### A6-ixccaiur-4: The CLI row-cap check uses an ad-hoc preamble parser
- Severity: Info. Confidence: High.
- Location: `Ix/Cli/FormalAiur.lean:2233-2350` (`parseBatchProofActiveCircuits`, `checkCompiledProofRowCap`).
- Why it is harmless: the proof-time Lean verifier enforces the same bound on the decoded batch (`batchPolicyOk` inside `verifyBatchDecodedPinned`, cap `MAX_BATCH_ROWS = 1 <<< 39`, `PinnedProductionVerifier.lean:62`). This holds via `ixVerifyOnce` → `checkDecodedBatch` (`Ix/Cli/BatchVerifierOnce.lean`), which `BatchVerifierLean.install` registers. `ixVerifyOnce_eq` ties it to `ixVerifyAccepts`. The CLI parser is redundant at cap 2^39.

## Q1: Hypotheses of the headline theorems

Headline: `compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` (`StreamDriverFixedE2E.lean:815`; general form at :691; guarded 133-bit variants at :1135 and :1245; `compiledIxVM_guarded_withCap_133` in `CompiledIxVMGuarded.lean`).

| Hypothesis | Class | Discharged by |
|---|---|---|
| hFrontDrv, hLinkDrv (front/link of pinned closure) | (i) CI | `CheckIxvmFir.sh` runs `ShippedLinkGate.ok`; `shipped_link_gate_single_run` turns `ok` plus native equations into these |
| hLinked / checkLinked (31 intrinsic substitutions) | (i) CI | inside `ShippedLinkGate.ok` (`guardedLinked_of_check`) |
| hCount = 2438, hExpand = 5, hFuel = 2^62-1, hFold, hPtrSlope = 1, hPtrSlack = 54, hRom = 47127817145548800 | (i) CI | gate literals; the pin JSON is byte-compared against a CI rebuild |
| hStrict, hroot, hpin | (i) CI | gate (`rootChecksFields8B`, `callableId entry == idx`) |
| hb, hex (package bytes = encoding of this link's certificate) | (i) CI | gate plus ensure-ixvm-c byte compare plus `ixvm-c` key line |
| hk, hkey, hsys, hdec, hbase, hplain, hfixed, hbl = 2, hqn ≥ 128, hqpow = 20 | (i) CI and (ii) runtime | gate / `CheckPinnedProfile.lean`; at runtime `ixVerifyOnce` rechecks `keyedBaseOk`, `keyedPlainOk`, `productionParamsOk`, and `checkFixed` |
| hshape (`keyIxVmC2p23ShapeOkB`, guarded variant only) | (i) CI | `Scripts/CheckPinnedProfile.lean` (ci.yml about line 1398) |
| hBind (`checkTranslatorBinding`) | (i) CI | `VerifyIxvmTranslateClosure.sh` (native CheckAll; exit = AND of all four booleans; the script ends with `test "${PASS}" = 1`, and PASS requires rc_all = rc_use = rc_check = 0, so it fails closed) |
| hRunTrans | (i) CI | generated `IxccAll.verify_run`, kernel-checked (All.lean, RootUse.lean) given `Facts` from native `agrees`; `#print axioms` guard counts are required |
| hT (work bound), the oracle experiment | (iv) assumed / model | ROM model of the verifier; probability statement |
| hΩ (`VSet.OmegaUniverses`) | (iv) assumed | set-theoretic universe hypothesis |
| Lean byte-ROM verifier = CLI Lean verifier = Rust verifier | (iv) boundary | CLI uses `ixVerifyOnce` (Lean); Rust only has to agree (`BatchVerifier.check`) |

Conclusion: the probability that a batch is accepted under cap 2^39 with key `key`, claims `ClaimsFor 0 d`, and `¬ IxVMVSetFullLeafConclusion hΩ d` is at most work/2^124 (2^133 for the guarded variant).
- `IxVMCompiledConclusion` gives `∃ p : VerifyParams` with `verify p = 1`, `blake3PureWords p.claim = d`, the header OK, and for check, checkEnv, eval and binding claims: `VerifyKernelSemantic`, an env model, and consistency.
- **CheckEnv over mutual blocks** (DISCLOSED as IX-19): `DeclFromLoaded` fixes only the name for a mutual definition member (v = 7), and `IndBlockMemberOrigin` fixes names only. Types and values of mutual and inductive members are not tied to the loaded bytes. No-False holds for the env model, but "this env's declared types are what was typechecked" is not covered for mutual members.

## Q2: Roots and gadget substitutions
- One root: `IxCCAiur.IxVM.verify` (`IxVM/PureVerify.lean`), entry 0, arity 9 (VerifyParams plus 8 digest words), checked by `pureVerifyRootArityOk`.
- `verify` is a Lean re-implementation of the IxCK checker path. The tie to IxCK is via the VerifySemantics proofs (`IxVM/VerifySemantics.lean`), not by compiling IxCK itself.
- Gadget substitutions: 31 certified bindings in `tools/ixvm-c.certified-bindings.json`, checked by `checkLinked` in the gate.
- `PtrEqReflect.lean` (`checkReflEqProgram`, `evalCall_refl_of_checkReflEq`) certifies functions that return true on equal values. The ptr_eq short-circuit is then sound only if ptr_eq = 1 implies equal heap values, which is an Aiur memory-model boundary.

## Q3: Guesses, advice, FuelErase, row cap, wraparound
- Guesses: the certified build refuses `--enable-guesses`, `--partial-eval`, `--field-lower`, `--emulate-goldilocks`, limb-add and wide fields (`Main.lean:596-631`; negative cases in `IxCCAiur/tests/certified-ixvm-gate.sh`).
- Advice and hints: carried inside `VerifyParams`, which is existentially quantified in the conclusion, so adversarial advice is covered by `verify`'s soundness.
- FuelErase: requires literal fuels ≥ minFuel and clock ≤ minFuel. Static check: `rowCap·slope + slack ≤ minFuel`, which holds at 2^62-1 (see A6-ixccaiur-2). Wire fuel 2^62-1, Blake3 block fuel 2^56-1, depth bound 64,334,624,364,429,615 ≤ 2^56. All literals are below p.
- Row cap: the Lean verifier enforces a weighted cap of 2^39, with `keyCircuitRowWeightFull ≥ 1` (`one_le_circuitRowWeight`).
  - The zero-weight circuit 134 appears only in the aggregation mirror (`WireBridge.mirrorKeyCircuitRowWeight`, `Scripts/CheckIxvmChildKeys.lean`). It is not on the direct path; that path belongs to A10/A11.
- Wraparound: rom_depth = 85725·2^39 < p. Public words are u32 values packed in little-endian, so they are canonical.

## Q4: Pin chain
- Content digests:
  - The `ixvm-c` key line: package BLAKE3 plus VK digest.
  - `ixvm-c-pin`: BLAKE3 of the pin JSON.
  - CI rebuilds the `.ixa` from source on a cache miss and byte-compares both the package and the pin.
  - `ixcc-aiur verify-ixvm-pin` has a negative control.
- Self-declared fields: `certified_build`, `row_cap`, counts, `shape_ok` and similar are written by the driver. `CheckFormalKeys.parseCompiledIxvmPinJson` only checks them for consistency. They are bound to source only through the rebuild and the gate literals. The pin's `shape_ok: false` is a different driver field from `hshape`.
- `--dev-keys` bypasses the VK pin only together with an explicit custom artifact or VK.
- `--allow-uncertified-ixvm` alone still requires the committed VK, package and entry (`FormalKeys.lean:304-470`).
- Both flags set certified = false, which makes the CLI print "theorem: none".

## Q5: Public input and entry
- Claim = `[1, idx, d0..d7]`. The CLI builds it with `buildClaim index (packedDigestKey (blake3 claim))`, packing LE 4-byte words, which matches `blake3PureWords`.
- idx comes from the pinned entry (0), and `rootChecksFields8B` requires `callableId entry == idx`. The entry index is bound.

## Q6: Frontend CLI paths
See A6-ixccaiur-1. Standalone ElabClaim verify is flag-gated. Paired `--elab-proof` is not gated. All frontend routes print "theorem: none".

## Q7: sorry / native_decide
- No real `sorry`, `native_decide`, `bv_decide` or `ofReduceBool` in IxCCAiur. The text hits are docstrings or role names; the verifier rejects the `trustCompiler` role.
- CI runs KernelReplay and `#print axioms` guards (including the translate guards counted in the closure script).

## Boundary assumptions
- The Lean byte-ROM verifier model (`AcceptedBatchInWithCap`, `fixedCheckOf`) equals the CLI's `ixVerifyOnce` and the Rust prover/verifier (CertiFRI and MultiStark reviewers).
- Aiur memory: ptr_eq = 1 implies equal values; `HeapInROM` holds (Aiur reviewer).
- The BLAKE3 FFI equals the pure implementation.
- Native Lean compilation is faithful for the gate executables.
- The CI cache cannot be poisoned (the key covers the git trees of all source dirs and the pins).
- `VSet.OmegaUniverses`.

## Verified sound
- Pin chain and rebuild-from-source byte equality.
- Dev and uncertified flags cannot replace the committed VK.
- Entry and public-input binding.
- The row cap is enforced inside the Lean verifier.
- The certified build forbids guesses.
- Fuel arithmetic at 2^62-1.
- The translate-closure script fails closed (`test "${PASS}" = 1`; PASS requires every rc to be 0 and every guard count to be at least 1).
- `hshape` holds on the pinned key.
- No sorry or native_decide.

## Coverage
- Read in depth:
  - StreamDriverFixedE2E headlines, ShippedLinkGate and ShippedLinkGateSound, CompiledIxVMGuarded
  - The CompiledChain conclusion and `AcceptedBatchInWithCap`
  - VerifySemantics origin definitions
  - CLI verify/pin/key paths and `ixVerifyOnce`
  - CI jobs, `VerifyIxvmTranslateClosure.sh`, CheckAll and Front, the pin and key files
- Skimmed: FuelErase, PtrEqReflect, CheckFormalKeys pin parse, CheckIxvmChildKeys, CompiledEndToEnd (signatures only), certified-ixvm-gate.sh.
- Not reached:
  - CompiledIxVM128 and CompiledDriverBridge bodies
  - The individual PrimLink, BigNat, CompressionIntrinsics and Gadgets equivalence proofs
  - `checkLinked` / `guardedLinked_of_check` internals
  - ParamsEntry, StructuredEntry, WitnessIO
  - CompiledPackageChecks in detail
  - The Rust `crates/ixvm` pin policy beyond flag parsing
