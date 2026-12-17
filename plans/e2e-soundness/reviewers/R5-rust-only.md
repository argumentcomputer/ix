# R5-rust-only: places where Rust alone decides accept or reject (round 2)

Trees: Ix `/home/sam/repos/ix.audit-694` @ 3772dda3b, CertiFRI `/home/sam/repos/CertiFRI.audit-05` @ 784c2b8, Plonky3 `~/.cargo/git/checkouts/plonky3-7d8a3b21a665a86f/3152b14`, lean-ffi `~/.cargo/git/checkouts/lean-ffi-f0598033555ac6f7/4c31ba5`. This was a read-only review. Nothing was built or run.

## Findings

### R5-rust-only-1: under `--rust-verifier`, a shrunk (IXSTARK6 v3) proof is decided by the Rust compact decoder and verifier, which accept non-canonical FRI arity schedules (C2-1 applies to the shipped EP1 proofs)
- **Severity:** Medium on the opt-in `--rust-verifier` route. None on the default route.
- **Confidence:** High that the difference exists. Medium on how many soundness bits it costs.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/crates/stark-shrinker/src/compact_codec.rs:1037-1052`. Each `log_arity` is only range-checked (`0 < la <= max_log_arity`, `la <= cur_log_h`), and the total reduction is checked. There is no canonical-schedule check.
  - `/home/sam/repos/ix.audit-694/crates/stark-shrinker/src/tiling2_backend.rs:5817-5880` (`verify_compact_proof_with`: decode, then canonical re-encode equality, then `verify_multiple_claims`). The re-encode only round-trips the schedule the proof chose.
  - `/home/sam/repos/ix.audit-694/Ix/Cli/BatchVerifier.lean:507-571`. `checkOuter` returns early when the mode is not `.lean`, so `OuterCompact.outerAcceptsStrict`, which enforces the canonical schedule, never runs.
  - `/home/sam/repos/ix.audit-694/crates/stark-shrinker/src/params.rs:95-132` (the EP1 lb5 presets: `max_log_arity = 3`, `commit_pow = 0`).
- **Scenario:**
  1. A user runs `ix verify --rust-verifier <shrunk proof>`.
  2. The Lean pre-checks run in every mode: envelope, outer-input pins, `validateOuterInputs`, `checkPayload` and `pinnedWideEntry`. The Rust outer verifier then decides alone.
  3. A prover picks any per-round arity schedule in `[1, 3]` that sums correctly, rather than the canonical greedy one. With `commit_pow = 0`, the prover can grind over the schedule choices before the commit-phase challenges. The FRI soundness bound that Lean proves is stated for the canonical schedule.
  4. The flexibility costs a few bits on the commit-phase term (C2-1 estimated about 12.5 bits in the worst case). It does not let a prover forge a false statement outright.
- **Refutation attempts:**
  - I checked whether the re-encode equality in `verify_compact_proof_with` pins the schedule. It does not: it re-emits the decoded `log_arities`.
  - I checked whether `Tiling2PinnedVkVerifier::from_vk_bytes` or the shrinker digest binds the schedule. Neither does: they bind `max_log_arity`, not per-round arities.
  - I checked whether the Lean checks that still run in rust mode (`validateOuterInputs`, `checkPayload`) inspect the FRI schedule. They do not.
- **Fix:** Enforce the canonical schedule in `compact_codec` (the Lean `outerAcceptsStrict` rule: `la_i = min(max_log_arity, cur_log_h - (log_blowup + log_final_poly_len))`). Alternatively, refuse `--rust-verifier` for IXSTARK6 inputs. This fixes C2-1 for every path, not only rust mode.

### R5-rust-only-2: `--rust-verifier` drops more Lean checks than its help and docs say; the docs do not mark it non-production
- **Severity:** Low (documentation and policy).
- **Confidence:** High.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/Ix/Cli/BatchVerifier.lean:156-190`. In `check`, `.rust` runs `rust` and then prints `rustOnlyNotice`.
  - `BatchVerifier.lean:358-372`. `checkFixed` (consumerKeyCheck) is skipped unless the mode is `.lean`.
  - `BatchVerifier.lean:507-571`. `checkOuter`, which covers `outerAcceptsStrict`, the outer claim check (`outerClaimOkTiling2Checked` / `outerClaimOkWideWithEntry`) and `outerKeyChecksPinnedVk`, is skipped.
  - `/home/sam/repos/ix.audit-694/Ix/Cli/VerifyCmd.lean:358` (flag help).
  - `/home/sam/repos/ix.audit-694/docs/cli.md:84` reads "Rust verifier alone (incompatible with `--ixvm-vk` / `--aggr-vk`)". It omits `--qrom64` and `--partition-only`, does not say "not production", and does not mention that the outer Lean verifier, the outer claim and key checks and consumerKeyCheck are skipped.
  - `/home/sam/repos/ix.audit-694/docs/stark-parameters.md:356-357`.
- **Scenario:** An operator reads cli.md, takes `--rust-verifier` as a faster equivalent, and scripts it. The banner says "theorem: none", but the default route also prints "theorem: none" in 0.5 (cli.md:88). So neither the banner nor `--require-theorem` tells the two routes apart.
- **Refutation attempts:**
  - The runtime notice does exist: `rustOnlyNotice` (`BatchVerifier.lean:99-100`), `outerNoticeFor` (473-477), `ClaimPolicy.lean:1256`, and `theoremApplies` is false under `.rust` (`ClaimPolicy.lean:679`).
  - The refusals are correct: rust with `--ixvm-vk`/`--aggr-vk`, with qrom64 (`VerifyCmd.lean` around 223-240 and `BatchVerifier.lean:161-163`), and with `--partition-only`.
  - So users are informed at run time. The gap is that the docs undersell what is dropped.
- **Fix:**
  - Document in cli.md and security.md that the mode is for diagnostics and differential testing, not production, and list the dropped checks: Lean batch verifier, production pure-Lean verifier, consumerKeyCheck, `outerAcceptsStrict` (canonical FRI schedule), the outer claim check and `outerKeyChecksPinnedVk`.
  - Consider hiding the flag under `ix legacy`/dev, or requiring `--dev-keys`-style acknowledgement, until R5-rust-only-1 is fixed.
  - What a user loses: every Lean-proved check on the verdict. The key-pin, artifact-digest and claim-recompute checks that run in Lean in every mode still apply (see Verified sound).

### R5-rust-only-3 (Info): `.internal` mode makes every non-`ix verify` acceptance Rust-only, but all such outputs are re-bound later
- **Severity:** Info.
- **Confidence:** High.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/Ix/Cli/BatchVerifier.lean:71` (`modeRef` defaults to `.internal`) and 159.
  - `select` is called only at `VerifyCmd.lean:222` and `MarginCmd.lean:129`.
  - Internal callers:
    - `FormalAggregate.lean:710-919` and 975-1081 (`accept`, `acceptSlot`, `bindingProof`, `autoBindingProof`);
    - `CatalogAggregate.lean:421` (`acceptCatalog` in `ix aggregate --ixc`);
    - `FormalAiur.lean:2370` (shard-proof index reuse);
    - `CompressCmd.lean` input checks.
- **Scenario:** A Rust false accept of an input proof during `ix aggregate`, `ix prove --aggregate`, `ix compress` or a cached reuse.
- **Refutation (why it is Info):**
  - Each of these feeds a prover whose output is re-checked. Aggregate inputs are verified in-circuit by the aggregation program, and the resulting root is checked by the default `ix verify` (`.lean`). A11 Q6 shows the compress input is bound in-circuit.
  - A false accept therefore costs prover time or yields an unprovable or rejected output. It does not yield a wrong final verdict.
  - The only user-visible effect is a printed line ("verified proof … reused" in `ix shard`) that is not an `ix verify` verdict.
- **Fix:** None required. Consider wording the `ix shard` reuse message as "accepted by the Rust verifier".

### R5-rust-only-4 (Info): the env-var preprocessed cache is honoured on verify paths but can only cause rejection
- **Severity:** Info.
- **Confidence:** High (definitive for the commitment and circuits).
- **Locations:**
  - CertiFRI `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/system.rs:518-593` (`new_with_optional_env_cache`).
  - CertiFRI `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/cache.rs:239-246, 333-440, 725-960`.
  - Ix `/home/sam/repos/ix.audit-694/crates/aiur/src/trace/stark.rs:520-575` (`build_system_with_fri` calls `System::new` at 557).
  - Ix `/home/sam/repos/ix.audit-694/crates/aiur/src/trace/stark/wide.rs:1233-1320` (`System::new` at 1277 and 1309).
  - `/home/sam/repos/ix.audit-694/crates/aiur/src/trace/stark/batch.rs:5431-5442`.
  - `/home/sam/repos/ix.audit-694/crates/stark-key/src/lib.rs:620-668`.
- **Scenario:** An attacker who can write the directory named by `MULTI_STARK_PREPROC_CACHE_DIR` plants an entry whose `prep_meta.commit_roots` or circuits differ from the honest ones. The "MAC" is unkeyed (`derive_key(META_MAC_DOMAIN, payload)`), so the attacker can forge it.
- **Refutation (why it only rejects):**
  - Inner verify path: the cache-supplied `preprocessed_commit` and circuits are serialised into `verifying_key_bytes` (`stark_key::try_to_bytes_named` includes every circuit plus the `preprocessed_commit` roots and indices). Lean checks that key's BLAKE3 against `tools/formal-aiur.keys` in all modes (`FormalKeys.checkCompiledIxvmPin` at 304-325, `FormalKeys.check` at 614-621, `FormalAiur.verify` at 3077-3175). Any difference therefore rejects.
  - Wide outer path: the prep roots feed the shrinker digest, which is compared with the pin in Rust (`aiur_shrinker.rs:1335-1490`, `check_derived_for` at 609-631, fail-closed when no pin exists at 566-590).
  - Tiling2 pinned-VK path: `decode_outer_vk_v6` builds `System` directly and never consults the cache.
  - `graph.degrees` is outside `vk_digest`. It feeds only Ix `retune_with_policy`, whose output is serialised into the pinned key, and the verifier does not use it.
  - Ix never sets or reads the variable, and the Nix wrapper sets only `LEAN_SYSROOT`.
  - The exception is `--dev-keys` with custom artifacts, which is unpinned by design.
- **Fix:** Optional hardening: ignore `MULTI_STARK_PREPROC_CACHE_DIR` when the system is built for verification (`for_batch_verification*`, `WideOuterSystem::build` without `keep_prover_key`). Alternatively, rename the MAC so nobody assumes it authenticates.

## Boundary assumptions
- The `blake3` crate (used by `DomainBlake3`, the Merkle/transcript hashers and `Address.blake3` via Blake3.lean's Rust backend) is a correct BLAKE3.
- lean-ffi `as_bytes`/`as_str`/`unbox_u64` (`object.rs:105, 665-670, 813-819`) are sound for well-typed Lean objects. Lean guarantees the types at the `@[extern]` boundary.
- `panic = "abort"` (`/home/sam/repos/ix.audit-694/Cargo.toml:44-52`): a Rust panic on a verify path terminates the process with a non-zero status, so it is never an accept.
- The Ix release profile leaves `debug-assertions` and `overflow-checks` at their release defaults (off). Nix builds `-p ix-ffi --features parallel,net` with `-Ctarget-cpu=x86-64-v3` (`flake.nix:127`), and postPatch sets `nativeExecutors := false`.
- A user who passes `--rust-verifier` or `--dev-keys` accepts the Rust TCB. The runtime notice says so.

## Verified sound
- **Table of every place where Rust alone decides:**

| Path | Who decides | Consequence of a wrong Rust accept | Caught later? |
|---|---|---|---|
| `ix verify --rust-verifier`: direct IxVM, aggregate, catalog, frontend elab (artifact route), dynamic | Rust batch verifier. Lean still checks the artifact digest and key pin, recomputes the claim, and runs both the Lean and Rust validators on a dynamic VK | Wrong verdict, printed with `rustOnlyNotice` / "theorem: none" | No. The Lean verifier, production verifier and consumerKeyCheck are skipped. `--require-theorem` refuses the route |
| `ix verify --rust-verifier`: shrunk 1-hop/4-hop, zk | Rust outer verifier, Rust chain and claim check, Rust VK decode. Lean pre-checks still run | Wrong verdict (R5-rust-only-1) | No. `outerAcceptsStrict`, the Lean outer claim check and `outerKeyChecksPinnedVk` are skipped |
| `.internal`: `ix aggregate`, `ix prove --aggregate`, `ix compress` inputs, binding proofs, `acceptCatalog`, shard-index reuse | Rust | Inputs reach the prover | Yes: re-proved in-circuit, and the final `ix verify` in `.lean` re-checks (R5-rust-only-3) |
| `ix margin verify --proof` | Calls `select`, so `.lean` by default | — | — |
| `ix catalog verify` | Rust structural check (manifest and pieces). No proof verdict. `CatalogAggregate.catalogMembers` re-hashes the pieces and re-parses them with Lean `deEnvVerifiedLazy` | — | — |
| `ix legacy verify` (L3 pairing) | Rust alone, with `rustOnlyNotice` | Legacy command only | — |

- **Field-by-field comparison of the claim and chain logic** (`Tiling2ClaimShape::validate`/`encode_claims` at `tiling2_backend.rs:145-273`, `HopPin::validate` at `aiur_shrinker.rs:848-870`, `chain_hop_statements_checked` at 991-1003, `check_header_against` at 2871-2941) **with Lean** (`OuterCompact.lean:152-280`):
  - Claim reconstruction and hop chaining are equivalent.
  - Rust additionally range-checks `bus_code`/`root_key` < ORDER. Lean gets the same effect by comparing with the canonical decoded claims.
  - The only check that rust mode loses on this logic is the canonical FRI schedule (R5-rust-only-1). The Lean outer key check is replaced by the Rust VK decode checks (`decode_outer_vk_v6`: recomputed vk digest, `check_well_formed`, `admitted_budget`, pinning = 0, PoW/lb bounds).
- **A8-2 (key parameters vs system config):** in rust mode, `system.rs:402-433, 497-512` verifies with the same in-memory `System` from which `verifying_key_bytes` is serialised, and Lean pins that key's digest in all modes. The risk stays latent (Info).
- **`debug_assert` on verify paths:**
  - CertiFRI `verifier.rs:693` (quotient width) is backed by the unconditional `verify_shape` at 1120-1130, which is called at 242 and at `batch.rs:935`.
  - `verifier.rs:676` concerns values computed from the trusted circuit.
  - `lookup.rs:278` and `graph.rs:325` are backed by `check_well_formed`.
  - `fri_batching.rs:166` concerns internal weights.
  - The others are prover-only (`pinning.rs:75`, `spill.rs:2352/2533`, `pcs.rs:224`, `lookup.rs:1200`).
  - In p3, `zip_eq` has length checks in its constructor, and the `reverse_bits_len` bit length is bounded by the shape checks.
  - None of these is load-bearing.
- **FFI error mapping:**
  - `rs_formal_system_verify` (`/home/sam/repos/ix.audit-694/crates/ffi/src/formal.rs:363-376`) maps through `io()` (52-59): Err becomes an IO error. The returned Nat (shard count) is ignored, and acceptance means only that no exception was raised.
  - The shrinker verify externs (`/home/sam/repos/ix.audit-694/crates/ffi/src/shrinker.rs:327-400, 1017-1085`) return `Ok(String|ByteArray)` only after `verify_aiur_*` returns Ok, and Err otherwise.
  - On the `.lean` path the `_inputs` ByteArray is parsed by Lean `OuterInputs.parse` and cross-checked by `validateOuterInputs`.
  - Digest arguments must be exactly 32 bytes unless `dev_keys` is set (`shrinker.rs:46-63, 948-990`).
  - `BatchVerifier.check` in `.lean` (`BatchVerifier.lean:166-190`) treats a Rust exception as disagreement. It never swallows the exception into an accept.
  - No verify extern returns a `Bool` or a struct with default fields (checked with rg over the `@[extern]` declarations in `Ix/Cli`).
  - `rs_stark_key_validate_v6` is always paired with the pure-Lean validator, with digest agreement required (`ClaimPolicy.lean:908-914`), so it is not Rust-alone.
- **Unsafe blocks reachable from `ix verify`:**
  - `blake3_simd.rs`: not on the verify path. Its callers are commit and tree building (`spill.rs`, `spill_zk.rs`) and cache load (`cache.rs:2622-2743`). Merkle verification uses `CpuMmcs = MerkleTreeMmcs<…, SerializingHasher<DomainBlake3>, …>` (`spill.rs:67, 1683-1695, 1853-1897`), and `DomainBlake3` calls `blake3::Hasher` (`domain_blake3.rs:253-290`). The SIMD code is differentially tested against `DomainBlake3` on all backends, over 27 row lengths up to 16392 bytes (`blake3_simd.rs:2186-2190`). The one place it is reachable is cache load, which falls under R5-rust-only-4: rejection only.
  - The `crates/ffi` verify side uses only lean-ffi accessors: `as_bytes` (`from_raw_parts` over `lean_sarray_cptr`/`len`), `as_str` (`from_utf8_unchecked` on a Lean String, which Lean guarantees is UTF-8) and `unbox_u64`. These are sound under Lean's typing of the `@[extern]` signature.
  - `stark-verifier-native` and `ixvm-native` are not dependencies of `crates/ffi` (`crates/ffi/Cargo.toml`), and `native-executors` is opt-in and prover-only, so they are unreachable.
- **A1-1 (BLAKE3):**
  - The pure `--ixvm-vk`/`--aggr-vk` verifier hashes with CertiFRI's pure-Lean `CertiFri.P3.blake3` and domain hashers. These carry no `implemented_by`/`extern` (rg found none in `Ix/Cert/MultiStark` or CertiFRI). `Ix/Cert/MultiStark/Blake3Parity.lean` proves them equal to `Blake3.Pure` for all 11 domains.
  - `Address.admissionHash` is `@[implemented_by Address.blake3]` (`/home/sam/repos/ix.audit-694/Ix/Address/Admission.lean:23`), so it runs the Rust `blake3` backend.
  - Differential evidence for that substitution (`/home/sam/repos/ix.audit-694/Tests/Ix/Kernel/AddressPure.lean`):
    - empty input and "Hello" (both checked against `Address.blake3`);
    - a known-answer test for the empty digest, on `blake3Pure` and `admissionHash`;
    - 11 pattern lengths: 0, 1, 63, 64, 65, 1023, 1024, 1025, 2048, 2049, 3072;
    - a check that `implemented_by` is `Address.blake3`;
    - plus the Blake3 package's own cross-tests.
    - There are 13 inputs in total, all deterministic. There is no random or large (>3072 B, multi-level tree) coverage.
  - `Blake3.Pure` runs at runtime in `Ix.SpecDigest.specDigest` (`SpecDigest.lean:392`, called from `ClaimPolicy`, `FormalAiur` and `TableAdmission`). That hash is over a fixed build constant. `Ix/Prover/Compiler/Identity.lean:80` uses it at elaboration time.

## Coverage
- **Read:**
  - `BatchVerifier.lean`, the `VerifyCmd.lean` dispatch, the relevant parts of `ClaimPolicy.lean`, `FormalAggregate.lean`/`FormalAiur.lean`/`FormalKeys.lean`, `CatalogAggregate.lean`, `MarginCmd.lean`, `CompressCmd.lean`;
  - the verify sections of `crates/ffi/src/formal.rs`/`shrinker.rs`/`catalog.rs`, and lean-ffi `object.rs`;
  - `ix-prover/src/system.rs`, the key paths of `aiur/src/trace/stark{,/batch,/wide}.rs`, `stark-key/src/lib.rs`;
  - `stark-shrinker` (`aiur_shrinker.rs`, `tiling2_backend.rs`, `compact_codec.rs` FRI section);
  - CertiFRI `system.rs`, `cache.rs`, `verifier.rs`, `p3_adapter/{spill,domain_blake3,blake3_simd}.rs`;
  - the docs (`cli.md`, `stark-parameters.md`, `quickstart.md`, `claims.md` mentions).
- **Not reviewed or only skimmed:**
  - whether the CertiFRI inner batch verifier (non-compact `IXAGGR2`/`IXAIUR2` under `--rust-verifier`) enforces a canonical arity schedule. I checked C2-1 only for the compact codec;
  - the line-by-line integrity of `IX_TABLE_ADMISSION_CACHE` (Lean, all modes);
  - the full `stark_key::from_bytes` validator;
  - the `ix legacy` L3 pairing internals;
  - the unsafe code in `blake3_simd.rs` itself (off the verify path);
  - the `net`-feature (iroh) code, which no verify path calls.
