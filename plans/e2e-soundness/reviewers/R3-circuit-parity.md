# R3-circuit-parity: round-2 deep dive (in-circuit verifier parity)

Trees: Ix `/home/sam/repos/ix.audit-694` @ 3772dda3b, CertiFRI `/home/sam/repos/CertiFRI.audit-05` @ 784c2b8.
Paths below are relative to the Ix tree unless they start with `CertiFRI:`.
This report builds on A10, A11, A12, C2 and C3 and does not repeat their findings.

## Findings

### R3-1: the fixed-IxVM-key aggregator's unsegmented-ROM flag is a syntactic heuristic, strictly weaker than the native predicate, and the fixed path has no forbidden-MEMSEG check
- **Severity:** Low. Not reachable with the shipped pinned keys.
- **Confidence:** confirmed (code), plausible (exploitability for a non-pinned key).
- **Location:**
  - `MultiStark/MultiStark/FixedIxvmKey.lean:313-352` (`circuitHasMemseg`, `circuitHasUnsegmentedRom`);
  - `MultiStark/MultiStark/FixedIxvmKey.lean:945` (`HAS_UNSEG_ROM` baked from that heuristic);
  - `MultiStark/MultiStark/Modules/FixedIxvmKey.lean:597-605` (`assert_unsegmented_rom_shards_ok_fixed`), called at :940 (`verify_batch_fixed`) and :1059 (fixed range root);
  - `MultiStark/MultiStark/FixedIxvmKey.lean:984-986` (`aggregateDigestWithIxvmKey` accepts any key that `parseIxvmKey` accepts).
  - Native predicate for comparison: `crates/aiur/src/trace/stark/batch.rs:3310-3415`, enforced at :3783; Lean `Ix/Cert/MultiStark/AdmissionSpec.lean:1966`.
- **Scenario:**
  - The fixed heuristic flags a circuit only in two cases:
    - some lookup's multiplicity node is literally `neg _` or `sub (const 0) _`, with args `[const 2, const w, ...]` of length w+3;
    - preprocessed height > 0 and some arg references a Main column.
  - Native also flags all of the following, which the heuristic misses:
    - a non-bool or unbounded multiplicity of any other form (`mul(const p-1, x)`, a bare `var`, sums);
    - dynamic (non-constant) channel tags not proven different from ROM;
    - lookups with empty args;
    - the 2^24 bound-sum overflow.
  - Any circuit containing a single `[const 16, const _, _]` lookup counts as "memseg" and is exempt entirely. Native requires the *canonical* `<ROM:w>` memseg shape (`circuit_memseg_width`).
  - The fixed batch path never runs `assert_no_forbidden_memseg`, which the generic path runs (`StarkVerifier.lean:3877`), and `parseIxvmKey` (:560) has no admission check of that kind.
  - Suppose a fixed aggregator is built (`aggregateDigestWithIxvmKey`) for an IxVM key that has a witness-valued fixed-address ROM table the heuristic misses. Then a multi-shard batch is accepted in-circuit.
  - Gain: each shard instantiates its own copy of that table, so the same address can return different values in different shards. ROM/memory consistency across the whole execution breaks, which is enough to prove a false IxVM evaluation and hence a false typechecking claim.
- **Refutation attempts:**
  - For the keys actually shipped, native = false is evaluated in CI. `.github/workflows/ci.yml:1948-1957` builds and *runs* `check-ixvm-child-keys --fixed ixvm-c.rust.key.bin aggregation-c.rust.key.bin`. `Scripts/CheckIxvmChildKeys.lean:596-626` then calls:
    - `checkFixed` → `WireBridge.FixedChild.checkKey` (`IxCCAiur/.../FixedChildPolicy.lean:26-28`);
    - `checkChildKey` (`CompiledIxVMAggrExecution.lean:141-144`).
  - Both require `keyOk && !keyHasUnsegmentedRom`, and `keyOk` includes `!keyHasForbiddenMemseg` (`Ix/Cert/MultiStark/PinnedVerifier.lean:569-571`).
  - The default ixvm-c digest is bound by the pinned aggregation-c key and the allowed blob, so a relying party cannot be handed another fixed aggregator without the digest changing.
  - The exposure is therefore limited to someone building and *trusting* a fixed aggregator for a different key.
  - The IxVM-A run (`--fixed-a`) is not in CI. IxVM-A is non-default, and `aggregate.rs:1376-1408` records that the in-circuit detector flags it, so it is single-shard in practice.
- **Fix:**
  - Compute `HAS_UNSEG_ROM` at template-build time with the native predicate (`StarkKey.systemHasUnsegmentedRom` / `AdmissionSpec.circuitHasUnsegmentedRomPull`).
  - Have `parseIxvmKey` / `aggregateDigestWithIxvmKey` reject `keyHasForbiddenMemseg`.
  - Alternatively, make `aggregateDigestWithIxvmKey` refuse any key whose native predicate is true. A single-shard-only fixed aggregator is useless anyway.
  - Add `--fixed-a` to the CI `check-ixvm-child-keys` run.

### R3-2: the generic in-circuit unsegmented-ROM detector is a ~2000-line hand port with no equivalence argument; it is known to diverge from native (stricter on IxVM-A)
- **Severity:** Low. Soundness relies on the boundary in "Boundary assumptions", item 1.
- **Confidence:** plausible.
- **Location:**
  - `MultiStark/MultiStark/Modules/StarkVerifier.lean:2309-3004` (`build_bool_facts`, `build_bool_facts_lite`, `aff_nonneg_ub`, `node_nonneg_ub`);
  - `MultiStark/MultiStark/Modules/StarkVerifier.lean:3480-3604` (`circuit_unseg_rom_lks_loop`, `circuit_has_unsegmented_rom`, `assert_unsegmented_rom_shards_ok`), called at :3879 and at `Aggregation.lean:1257-1258`;
  - native counterpart `crates/aiur/src/trace/stark/batch.rs:3310-3415`;
  - documented divergence at `crates/ix-prover/src/aggregate.rs:1376-1408`.
- **Scenario:** if the port answers false on a key where native answers true, a multi-shard batch of that key verifies in-circuit (same gain as R3-1). The keys that reach the generic detector are:
  - (a) pinned ixvm-c and aggregation-c keys (native = false, CI-evaluated, so any divergence is harmless);
  - (b) Shape-17 external dynamic VKs (`Aggregation.lean:1466-1498`).
- **Refutation attempts:**
  - Shape-17 VKs that native flags are refused outright, whatever the shard count:
    - `Ix/Cli/ClaimPolicy.lean:891-896` → `StarkKey.validateExternalDynamicVkV6` (`Ix/Cert/MultiStark/StarkKey.lean:1222-1235`) rejects `systemHasUnsegmentedRom`;
    - `Ix/Cli/VerifyCmd.lean:108-133` validates every `--dynamic-vk` and always passes `validatedVkDigests := some ...`;
    - `refusalDynamicLinkStatement` (:1021-1059) and `refusalLinkedClaim` (:951-1006) require every VK digest surfaced at the root (Tier-1 statement or Mode-3a `LinkedCircuitEntry`) to be in that set.
  - So native ⇒ circuit is not needed on the ix CLI path.
  - It *is* needed for any relying party that checks only the aggregate STARK (the in-circuit verifier) without `ClaimPolicy`.
  - I did not compare the BoolAnalysis line by line with `AdmissionSpec.lean:542-1840`.
- **Fix:**
  - Either prove (or differential-test over a corpus of mutated keys) `circuit_has_unsegmented_rom = native` in the native ⇒ circuit direction,
  - or state in the aggregate claim's documentation that soundness of Shape-17 outputs requires the policy check.

### R3-3: the native, circuit and Rust verifiers accept any prover-chosen FRI arity schedule; only the CertiFRI Lean verifier enforces the canonical one (refines C2-certifri-diff-1)
- **Severity:** Medium, DOC-MISMATCH (proof coverage), as C2 rated it. Practical exploitability is Low: see the refinement below.
- **Confidence:** confirmed (acceptance of non-canonical schedules), plausible (quantified loss).
- **Location:**
  - circuit `MultiStark/MultiStark/Modules/PcsMultiArity.lean:259-273` (`extract_log_arities` only range-checks 1 ≤ la ≤ mla);
  - :849-897 (`verify_query` folds by the proof's la);
  - :1027-1046 (`verify_commit_multi`);
  - :1103-1105 (arities absorbed *after* all betas and the final poly, before query PoW and indices);
  - Rust `CertiFRI:multi-stark/src/p3_adapter/fri_batching.rs:424-440, 520-524`;
  - Lean `CertiFRI:CertiFri/MultiArity.lean:656-686, 727-745` (`shapeOkMultiArity` with `scheduleOfShape`).
- **Answers to item 4:**
  - **(a) Binding of width and depth before beta.**
    - Round i's opened leaf is `flatten_ext_list(evals)` = 3·2^la_i Goldilocks limbs. It is hashed with BLAKE3 derive_key context `multi-stark/v6/merkle/leaf` (`StarkHash.lean:15, 226-230`), standard length-injective BLAKE3 with block_len and counters.
    - Nodes use a separate derive_key context `multi-stark/v6/merkle/compress` (`Mmcs.lean:14-28`, flags 75).
    - `mmcs_verify_multi` (`Mmcs.lean:136-149`) requires every path to have exactly `lh` levels and to reach cap index 0. Here lh_i = log_cur_i − la_i = lfh + Σ_{j>i} la_j.
    - So, under BLAKE3 collision resistance, the root c_i (absorbed before beta_i, :480-491) binds leaf width and path depth *per position*.
    - It does not bind them *globally*: a malicious root can mix leaf widths or depths across positions. A prover can therefore hedge la_i after seeing beta_i, but each query then passes only on positions consistent with the width it finally picks.
    - C2's statement that "the prover can pick the whole schedule after seeing all betas" is accurate only in this hedged sense, which costs query acceptance.
  - **(b) Skipping a height.** Not possible in either verifier.
    - Circuit:
      - `verify_one_query` asserts the first bucket is at `log_gmax` (:921);
      - `rollin` (:835-845) consumes a bucket only at an exact round boundary;
      - `verify_query`'s Nil arm asserts `ro_rest == Nil` and `log_cur == log_final` (:855-860).
    - Rust: `fold_query` checks the initial height, then `next_if` at the boundary, then `UnconsumedReducedOpenings` and `FinalFoldHeightMismatch` (`fri_batching.rs:631-699`).
    - Buckets are strictly decreasing (`insert_height_desc`, :503-516), so sequential consumption is complete.
    - Heights below lfh are never consumed and are rejected. This is equivalent to Lean `scheduleValid` (`MultiArity.lean:138-145`) plus `logFinalHeight ≤ h`.
    - Round count: `len(commits) == len(pow witnesses) == len(openings)` (:1073-1075) and `verify_commit_multi`'s Nil arm (:1031).
    - Sibling count is fixed by the exact-length patterns in `fri_fold{2,4}_list` / `fri_fold8` (:175-218).
  - **(c) Soundness loss.**
    - Outer presets have lb = 4 and lfp = 8, so lfh = 12. The circuit allows log_gmax ≤ 32, hence total reduction ≤ 20.
    - The number of schedules is the number of compositions of 20 into parts in {1, 2, 3}: 121415 ≈ 2^16.9.
    - Naive union bound (C2's model): the commit-phase term loses up to ~17 bits.
    - Per-round binding model (arity fixed at c_i, as argued in (a)): the per-round RBR error is quoted as uniform, `(3/4)/2^128` per round (`CertiFRI:docs/verified-128-bit-stark-design.md:2408-2412`). The only cost is extra rounds: at most 20 instead of the canonical ⌈20/3⌉ = 7, about 1.5 bits.
    - Neither bound is proved, and the hedging strategy in (a) is not modelled by CertiFRI. The doc's "binary round model covers variable arity" paragraph (:2394-2406) assumes R = `scheduleOfShape(..).length`.
  - **(d) Consumers.** `PcsMultiArity` is imported only by `MultiStark/MultiStark/StarkShrinkNarrow.lean:12,61` (via `StarkVerifierOuterHop`), that is:
    - `recursionSource`;
    - `compressWrapSource` (EP1 hop-1 compress-wrap and the FixedHop ladder hops).
    - All other in-circuit verifiers use `Pcs.lean`, which asserts mla = 1 (`StarkVerifier.lean` `verify_shard`), so their schedule is unique.
    - In OuterHop, the `is_inner` branch also forces mla = 1. Only `is_outer` (mla = 3, `StarkVerifierOuterHop.lean:3816-3831`) is affected.
- **Fix:** in `pcs_fri_verify`, recompute `foldSchedule(distinct_hs, lfh, mla)` (CertiFRI `scheduleOfShape`) and assert `arities` equals it. This is at most 20 rounds and cheap. Do the same in `fri_batching.rs`. This closes the gap without re-deriving any bound.

### R3-4: the `StarkVerifierOuterHop` docstring describes the old unsegmented-ROM heuristic
- **Severity:** Info, DOC-MISMATCH.
- **Confidence:** confirmed.
- **Location:** `MultiStark/MultiStark/Modules/StarkVerifierOuterHop.lean:17-19`, against code at :3614-3663, which is identical to `StarkVerifier.lean:3480-3604`.
- **Scenario:** the comment says the gate fires "whenever any circuit without ..." (the simple pull/preprocessed rule A10 described). The code is the full BoolAnalysis port, so a reviewer could misjudge which detector runs.
- **Fix:** update the docstring.

### R3-5: minor aggregation-shape observations (no soundness impact found)
- **Severity:** Info.
- **Confidence:** confirmed.
- **(i) `aggr_binding_eq_addr`** (`Aggregation.lean:1879-1888`) takes the *first* binding role byte equal to 8 (Eq). It does not check that the binding table is ordered or complete.
  - This matters only when the binding is not kernel-validated.
  - Shape 18 needs c0 validator ∈ {10, 11, 12, 13, 16, 17}. The relaxed ones (10/11/16/17) are always refused at the root (`ClaimPolicy.lean:850-862`), and 14/15 need `--allow-eval-claim` (:864-882). So no default path relies on it.
- **(ii) Catalog (Shape 16)** (`Aggregation.lean:962-995`) admits members with non-empty axioms, but the catalog claim does not carry them.
  - Mitigated: `Ix/Cli/CatalogAggregate.lean:306-358` re-admits every member through `ClaimPolicy.admit` and recomputes the root.
- **(iii) Cross-binding (Shape 15)** (:895-960) replaces the specific binding with the class and validator 5.
  - Validator 5 is flagged by policy.
  - The binding preimage's version byte is not parsed, but the preimage is bound by its address.

## Boundary assumptions

1. **Shape-17 / Shape-18 Mode-3a soundness assumes the relying party runs `ClaimPolicy` with validated VKs.**
   - The in-circuit `aggr_assert_security_envelope` (`Aggregation.lean:1319-1356`) and the generic detector are weaker than or unproven against native `validateExternalDynamicVkV6`.
   - `systemHasDynamicVkUnsafeWeight` has no in-circuit counterpart.
2. **Shipped-key properties are discharged by CI**, not in-circuit. This holds only for the files named in `ci.yml:1948-1957`:
   - native `!keyHasUnsegmentedRom` and `keyOk` for ixvm-c and aggregation-c.
   - The `ci.yml:1930` step only elaborates the script; the actual check is the :1948 run.
3. **BLAKE3 collision resistance with leaf/compress derive_key domain separation** is what binds FRI round arity per position (R3-3a).
4. **Policy/CLI binding of the fixed ixvm digest to the allowed blob** is what makes R3-1 unreachable for default proofs.

## Verified sound

- **Item 2: quotient domain and degree (no wrap or alias at two-adicity 32).**
  - Circuit:
    - `read_system` asserts 1 ≤ lb ≤ 4 (`SystemDeserialize.lean:650-651`) and `assert_circuits_qd_ok(circuits, 2^lb)` over every circuit (:656), so qd ≤ 2^lb ≤ 16;
    - `read_sys_params` admits only pinning = 1 (:617-638);
    - PCS heights ld + lb ≤ 32 (`heights_fit`, `log_gmax < 33`);
    - `ood_loop` asserts ld < 32 and slice count == qd (`StarkVerifier.lean:420-484`), with `reconstruct_ext_row` forcing a multiple of 3.
  - The verifier never builds the n·qd domain. Generators are used only at l ≤ 32, and `zh` is inverted with `inv_nonzero`.
  - The `quotient_degree_of` cap at 32 (for md ≥ 18) versus native 64 is unobservable, because qd ≤ 16 is enforced with the same function.
  - Native `verify_shape` (`CertiFRI:multi-stark/src/verifier.rs:1000-1124`, called at :242 and `batch.rs:935`):
    - checks the quotient opening width `expected_slices*extension_d` unconditionally, so the `debug_assert` at :693 is backed;
    - its `max_log_quotient_domain` is a prover-capability bound (`config.rs:348-350`), and the circuit's lack of it is only the parity gap already reported in A10-1.
- **Item 3: parameter literals agree at every site checked.**

  | Site | lb | nq | qpow | cpow | cap | lfp | mla | L |
  |---|---|---|---|---|---|---|---|---|
  | `Ix/Aiur/Parameters.lean:26-35` (inner default) | 2 | 128 | 20 | 0 | 0 | 0 | 1 | 5 |
  | `crates/aiur/src/trace/stark.rs:159-166`, `stark-key/src/lib.rs:1442-1447` | 2 | 128 | 20 | 0 | 0 | 0 | 1 | |
  | `StarkVerifier.lean:3716-3754` (in-circuit inner) | ==2 | ≥128 | ==20 | ≤32 | ==0 | ==0 | ==1 | 5 (RB/10) |
  | `CertiFRI:CertiFriP3/KeyChecks.lean:48-95` binary | ==2 | ≥128 | ==20 | ≤64 | | | 1 | 5 |
  | balanced: `params.rs:59-134`, `aiur_shrinker.rs:114-150`, `StarkShrinker.lean:101-122`, `PinnedProductionVerifier.lean:822-832`, `MultiArity.lean:39-102`, OuterHop `is_outer` | 4 | 58 | 28 | 0 | 0 | 8 | 3 | 8 (RB/28) |
  | compact = `ultraCompact400KBZk` | 4 | 55 | 30 | 0 | 0 | 8 | 3 | 10 (RB/45) |
  | fast | 4 | 62 | 24 | 0 | 0 | 8 | 3 | 8 (rejected by OuterHop) |
  | lb5 (balanced, ultra, fast) | 5 | 45, 44, 47 | 28, 30, 24 | 0 | 0 | 8 | 3 | 12, 13, 12 (not recursively verifiable: in-circuit lb ≤ 4) |

  - Row-budget constants were checked with a standalone `lean --run` script (`scratchpad/audit/r3/arith.lean`). RB = ⌊3p³/2^130⌋ = 13835058045618487300:
    - RB/10 = 1383505804561848730;
    - RB/28 = 494109215914945975;
    - RB/45 = 307445734347077495.
  - These equal the little-endian byte constants in `StarkVerifier.lean:759-765` and `StarkVerifierOuterHop.lean:~790-815`, and C(5,2), C(8,2), C(10,2) = 10, 28, 45.
  - **Minimum external VK accepted in-circuit (Shape 17):** lb = 2, nq ≥ 128, qpow = 20, cpow ≤ 32, cap = 0, lfp = 0, mla = 1, pinning = 1, lookups < 2^24, shards 1..65536, and the generic 220 / unique-decoding / Johnson floors. The policy floor applies on top.
- **Item 5: OuterHop vs StarkVerifier.** A full `diff` shows only these differences:
  - the header;
  - `rows_budget_le_{8,10,preset}`, which fails closed off-preset;
  - an added `assert_pinning_ok` at lb = 4 with L 8/10;
  - `verify_shard`'s `is_inner + is_outer == 1` replacing `lfp==0 ∧ mla==1` plus the inner asserts (generic floors kept);
  - removal of a redundant `assert_circuits_qd_ok` (already in `read_system:656`);
  - FRI dispatch to `PcsMultiArity` with lfp and mla.
  - No check present in StarkVerifier is missing in substance.
- **Item 6: aggregation shapes 13–16 and 18, and the Merkle trees.**
  - Merkle trees: leaf = blake3(0x00‖addr) (33 bytes), node = blake3(0x01‖L‖R) (65 bytes) (`Aggregation.lean:152-161`). They are domain-separated by prefix and length.
  - Odd levels are padded with node(x, 0^32) (:257-269). Forging needs a blake3 preimage of zero.
  - Present trees must be tag 226, non-empty, strictly sorted, with the root recomputed (:283-299).
  - Pair and structural pair:
    - discharge only right-only assumptions with left subjects or the left root;
    - left-before-right ordering prevents cyclic discharge.
  - Shape 13/14 keeps spec, binding and root and only re-labels validator 4→3 against a kind-0 IxVM binding claim.
  - Shape 15 requires unconditional children and equal classes.
  - Shape 18:
    - removes exactly one eval leaf (:1699-1714);
    - fixes the transitions 16/17 ↛ 12/13 and 12/13 → 12/13 (:1643-1696);
    - Mode 2 kernel-checks a 0-level-param `Eq` theorem against binding role 8 (:1892-1946);
    - Mode 3a forces a `LinkedCircuitEntry` into the output and so validator 12/13, which policy gates.
  - Every relaxation is visible in the output claim's validator, assumptions or linked tree.

## Coverage

- **Done:**
  - item 1: native, generic, fixed and policy paths, plus CI discharge;
  - item 2;
  - item 3: all definition sites listed;
  - item 4: `PcsMultiArity.lean` in full against `fri_batching.rs:410-700`, `Mmcs.lean`, `StarkHash.lean` leaf/compress, and the CertiFRI `MultiArity.lean` / design doc;
  - item 5: full diff;
  - item 6: `Aggregation.lean` shapes 0–18 dispatch, tree code and the policy gates.
- **Not done:**
  - line-by-line equivalence of the in-circuit BoolAnalysis (`StarkVerifier.lean:2309-3004`) with `AdmissionSpec.lean:542-1840` (R3-2);
  - exact per-arity RBR error terms inside CertiFRI's proofs, so R3-3(c) uses the doc's quoted uniform per-round error;
  - Shape-17 bridge-cert internals (`aggr_verify_bridge_cert`, :1411-1464) beyond A10-4;
  - `fri_fold4_list` / `fri_fold8` folding-order equality with `CertiFri foldRowMulti` (C2 compared Rust and Lean; the circuit was compared only structurally).
- No builds or runs were done. The only execution was a standalone `lean --run` arithmetic script in the scratch dir.
