# A10-recursion: in-circuit STARK verifier and aggregation programs

Reviewer: A10-recursion. Targets: Ix 0.5.0 RC `/home/sam/repos/ix.audit-694` @ 3772dda3b; CertiFRI `/home/sam/repos/CertiFRI.audit-05` @ 784c2b8 (Plonky3 3152b14a).
Method: built a checklist from the native verifier (`multi-stark/src/{verifier.rs,batch.rs,types.rs,system.rs,lookup.rs,p3_adapter/fri_batching.rs}`) and the Rust admission policy (`crates/aiur/src/trace/stark/batch.rs`). Then ticked each item off against the Aiur circuit (`MultiStark/MultiStark/Modules/*`). This was static reading only; nothing was built or run.

## Findings

### A10-recursion-1: the in-circuit verifier does not bound the quotient domain (`ld + log2(qd)`) the way the native verifier does
- **Severity:** Low (native/circuit acceptance divergence; no forgery path found).
- **Confidence:** High that the check is missing; Medium on the impact.
- **Native check:**
  - `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/verifier.rs:1043-1056` requires `ld <= max_log_degree && ld + zk_shift + log2(qd) <= max_log_quotient_domain`.
  - For non-zk V6, `max_log_quotient_domain() == max_log_degree()` (`/home/sam/repos/CertiFRI.audit-05/multi-stark/src/config.rs:348-350`).
  - The pinned `max_log_degree` is `32 - log_blowup = 30`. So natively `ld + log2(qd) <= 30`.
- **Circuit checks:**
  - `StarkVerifier::assert_log_degrees_ok` (`/home/sam/repos/ix.audit-694/MultiStark/MultiStark/Modules/StarkVerifier.lean:683-690`) checks `ld < 32`.
  - `Pcs::heights_fit` and `log_gmax < 33` (`/home/sam/repos/ix.audit-694/MultiStark/MultiStark/Modules/Pcs.lean:388`, `:989`) give `ld + lb <= 32`, i.e. `ld <= 30`.
  - `SystemDeserialize::assert_circuits_qd_ok` (`/home/sam/repos/ix.audit-694/MultiStark/MultiStark/Modules/SystemDeserialize.lean:487-497`) checks `qd <= 2^lb`.
  - Nothing ties `ld` to `qd`.
- **Scenario:** a circuit with `qd = 4` proved at `ld = 29` or `30` (or `qd = 2` at `ld = 30`).
  - The native verifier rejects it with `InvalidProofShape`; the in-circuit verifier accepts it.
  - The quotient domain is `2^31` or `2^32`. That is still within Goldilocks two-adicity (32), so the domains exist and the OOD and FRI algebra stays well defined.
- **Refutation attempts:**
  - Checked whether the row budget forbids such heights. `assert_row_budget` uses `rows_budget = ROUND_BUDGET/10`. It bounds weighted rows, not `ld` versus `qd`, and a single large circuit can stay under it.
  - Checked whether `log_gmax` already covers it. It does not: the quotient chunks are committed at height `ld + lb`, not `ld + log2(qd) + lb`.
  - I found no algebraic break: a zh/coset collision would need the quotient domain to exceed two-adicity.
- **Impact:** the circuit is not a refinement of the native verifier at the edge of its shape space. Statements of the form "the circuit accepts iff native `verify_batch` accepts" are false at these shapes. Practical forgery risk is negligible.
- **Fix direction:** in `ood_loop` or `verify_shard`, assert `ld + log2(qd) <= 32 - lb` per active circuit. Alternatively, document that the circuit admits a strictly larger shape set than native.

### A10-recursion-2: the circuit's unsegmented-ROM detector is a different heuristic from the native/Lean `keyHasUnsegmentedRom`
- **Severity:** Low. Tags: DISCLOSED, DOC-MISMATCH (partial).
- **Confidence:** Medium.
- **Locations:**
  - Circuit detector: `/home/sam/repos/ix.audit-694/MultiStark/MultiStark/Modules/StarkVerifier.lean:3554-3580` (`circuit_has_unsegmented_rom`) and `:3595` (`assert_unsegmented_rom_shards_ok`).
  - Fixed-key compile-time constant: `/home/sam/repos/ix.audit-694/MultiStark/MultiStark/FixedIxvmKey.lean:323-352` (`circuitHasUnsegmentedRom`) and `:945` (`HAS_UNSEG_ROM`).
  - Rust note that the detectors diverge: `/home/sam/repos/ix.audit-694/crates/ix-prover/src/aggregate.rs:1376-1407`.
  - Docs: `/home/sam/repos/ix.audit-694/docs/security.md:126`.
- **Scenario:**
  - The native admission policy (`crates/aiur/src/trace/stark/batch.rs:3766-3889`) refuses multi-shard batches for keys with an unsegmented ROM, because a sharded unsegmented ROM lets a prover split ROM multiplicities across shards.
  - The circuit enforces the same rule only for circuits its own syntactic detector flags. The detector looks for a negative-multiplicity pull of shape `[2, w, ...]`, or a preprocessed circuit whose lookup args reference main-trace columns.
  - For IxVM-A the detectors already disagree (the circuit is stricter, which is a completeness issue).
  - I did not establish agreement in the other direction, i.e. a key that native flags and the circuit does not, for the pinned `ixvm-c` and the aggregation keys. If such a key exists, a multi-shard batch under it is accepted in-circuit and refused natively.
- **Refutation attempts:**
  - For the fixed-key `aggregation-c`, `HAS_UNSEG_ROM` is computed at export time from the parsed IxVM key with the same heuristic. So the circuit and its pinned key are consistent with each other, but not with native.
  - docs/security.md says the in-circuit verifier does not inspect `keyHasUnsegmentedRom`. That is accurate in letter, but the reader is not told that a substitute heuristic is enforced, or that the two can disagree.
  - Generic-mode (kind 1, shape 17) external keys are covered only by the heuristic.
- **Fix direction:** prove or test that `circuitHasUnsegmentedRom` returns true whenever native `keyHasUnsegmentedRom` does, for every key admitted. The cheap version is a check in `check-formal-keys` over the pinned keys. The stronger version is a Lean lemma about the heuristic.

### A10-recursion-3: the "AST pins" are callee-presence and minimum-assert-count predicates, not exact-AST pins
- **Severity:** Info. Tag: DOC-MISMATCH relative to the brief's "exact-AST pins" wording.
- **Confidence:** High.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStarkRefinement/ProgramPin.lean:105-111` (`fnHasCallsAndAsserts`: `callees ⊆ calls ∧ minAsserts ≤ assertCount`) and `:458-475` (`RecursionVerifierAstPinned`).
  - `/home/sam/repos/ix.audit-694/Ix/Cert/Aggr/FixedIxvmKey.lean:1989+` (`FixedIxvmAggregateProgramAstPinned`) and `:2647` (universal pin over every accepted `(vkBytes, digest)`).
- **Scenario:**
  - The pin would still hold if an `assert_eq!` were weakened, for example by comparing the wrong operands or a tautology, or if a call's result were ignored. It only detects removed callees or a lower assert count.
  - The headline theorem `aggregated_root_sound` (`/home/sam/repos/ix.audit-694/Ix/Cert/Aggr/EndToEnd.lean:83-156`) is stated over the Lean constant `MultiStark.aggregateProgram` itself. So the observed semantics (`ObsFn`) are those of the exact program text, and the pin is only a regression tripwire.
  - The link from that Lean constant to the deployed key digest in `tools/formal-aiur.keys` rests on `lake run check-formal-keys` (`Ix/Cli/FormalKeys.lean`), not on a kernel theorem.
  - Separately, `AggrNodeHolds sem rootStmt` comes only from the explicit witness `t : AcceptedAggrTree`. No hypothesis ties `rootStmt` to `outClaimDig`, `allowedDig`, or the `ObsFn` derivation. The file discloses this in its "Scope Honesty Note"; it is listed here only because it bounds what the pins buy.
- **Fix direction:**
  - Describe these as structural or tripwire pins in the docs.
  - If exact pinning is wanted, pin `blake3(reprStr program)` against a kernel-checked literal. `Program.lean` already computes `recursionDigest`/`aggregateDigest` this way.

### A10-recursion-4: shape 17 `aggr_assert_codec_arity` silently accepts unknown codec values
- **Severity:** Info.
- **Confidence:** High.
- **Location:** `/home/sam/repos/ix.audit-694/MultiStark/MultiStark/Modules/Aggregation.lean:1380-1402`. Codec 1 and codec 2 constrain the arities; any other value falls through to `()`.
- **Scenario:**
  - A `DynamicLinkStatement` with a bridge and `codec = 7` is emitted with no arity check.
  - The statement still binds the external claim words exactly (`:1484-1489`) and `vkDigest = blake3(ext vk)`. So nothing false is asserted about the external proof.
  - Interpretation is deferred to the Mode-3a allowlist (`ClaimPolicy`), as the comment at `:1404-1410` says.
  - Relatedly, the `Check` (228) branch of `aggr_verify_bridge_cert` (`:1442-1445`) accepts `cert_claim_addr == cert_const` **or** `checked_const == cert_const`, which gives `cert_const` two possible meanings.
- **Fix direction:** reject codecs other than 1 and 2 in-circuit, or document that the codec is uninterpreted below policy.

### A10-recursion-5: completeness-only and encoding differences (no soundness impact)
- **Severity:** Info.
- **Confidence:** High.
- The circuit always requires exactly 2 opened rows per stage-1, stage-2 and preprocessed matrix (`StarkVerifier.lean:420-484`). Native allows `1 + opens_next_row`.
- The circuit requires inactive circuits to have `ph = 0` / `NoIdx` (`StarkVerifier.lean:513-540`). Native allows inactive preprocessed circuits with a zeta check.
- `ProofDeserialize::read_count` uses `UInt64::to_field`, which wraps mod p. This is encoding malleability of counts above p, which cannot be met by a finite stream.
- `ch_sample_bits` takes the first 32 bits of an 8-byte sample with no rejection, which matches native `sample_bits` (u64 mask, no rejection).

## Boundary assumptions
- **Root acceptance:** the relying party (CLI / `ix verify`) checks that the root's public `allowed_digest` equals `blake3(allowedOfDigests(pinned ixvm digest, idx, pinned aggregation digest, idx))` from `tools/formal-aiur.keys` (`/home/sam/repos/ix.audit-694/Ix/Cli/FormalKeys.lean:638-1000`, `Ix/Aggr/Protocol.lean:18-29`). The circuit only enforces self-consistency of the 80-byte blob, not which keys it names.
- **Canonical output:** at the root, the relying party checks `out_claim_digest` against claim bytes it parses and audits itself (`Ix/Aggr/Verification.lean`: no undischarged assumptions, subject tree = claimable set).
- **Knowledge soundness:** knowledge soundness of the outer and child STARKs, and recursive composition (`ChildKnowledgeAfter`, out of scope per the brief).
- **Key-to-source link:** the pinned key digests correspond to the Lean `MultiStark.aggregateProgram` / `aggregateProgramWithIxvmKey*` constants via `check-formal-keys` (outside the kernel).
- **Shape 17:** an external VK is trusted only as far as the envelope, `verify_batch` and the claim-word binding go. Its meaning is policy (`ClaimPolicy`), outside the circuit.
- **Hash assumptions:** BLAKE3 collision resistance for the allowed blob, the preimage channels, and the Merkle leaf/compress domains.

## Verified sound
- **Transcript (item 1):**
  - The seed is `multi-stark/v6` followed by `[D, mod tag, mod param, batching tag, lb, cap, lfp, arity, nq, cpow, qpow, pinning]`, built from the parsed params (`SystemDeserialize.lean:640-684`).
  - The shape observe order (D, mod tag, the vk_digest recomputed in-circuit, n, then the per-circuit tuple) matches `system.rs:779-818`.
  - The preamble order (headers, active bits, s1 cap, lds, claims, messages) matches `batch.rs:603-630`.
  - Pinning order is correct: z0, then pins, then β and γ, each observed back.
  - Per shard: shard index, s2 cap and accs, then α; q cap, then ζ; then opened values, tensor col/open challenges, per-round commit, PoW and β, final poly, arities, query PoW, and indices.
  - `ch_sample_field` rejects by recursion and is not steerable. A zero PoW witness is forced when bits = 0.
- **Shape:**
  - `ph == 2^ld` via `(1-is_zero(ph))·(2^l-ph)==0`; header == proof; active-bit count; inactive circuits have `ph = 0`.
  - The key fixes `nq` and the circuit floors it at 128. Also fixed: `qpow = 20`, `cpow ≤ 32`, `cap = 0`, `lfp = 0`, `arity = 1`, `lb = 2`.
- **FRI/PCS (item 2):**
  - Tensor cap `k_col + k_open < 33` equals native `tensor_shape_within_tier2_cap(..., 32)` (`fri_batching.rs:105-120, 394`).
  - `log_gmax ≤ 32`, tied to the max height (`h0 == log_gmax`). Fold with β and rollin with `β²·ro`. Final poly length 1 and `final_eval == folded`. Final height == lb. Every reduced opening is consumed.
  - Reduced openings use `x = 7·g^{rev}`, zero denominators are rejected, and `ro == 0` at height lb.
  - zeta ≠ 0. Per circuit, zh ≠ 0 via `inv_nonzero` in `trace_selectors`.
  - Quotient recomposition `Σ ζ^{i·n}·slice_i` with slice count == qd. The z0 point and shape checks hold.
- **MMCS (item 3):**
  - Frontier sort/merge dedups equal indices and asserts that digests and full rows are equal.
  - Rows at heights ≤ the next layer height must agree on merge; injection takes one side's rows consistently.
  - The final root is index 0, there is a single cap root, and the proof is fully consumed.
  - Leaf and compress use separate BLAKE3 derive-key domains (compress flags 75). Limbs are canonical.
- **Ranges (item 4):**
  - `ld < 32`, `k ≤ 8`, `md` equals the derived value, `qd ≤ 2^lb`, `ph` is a power of two, claim values satisfy `gl_lt_p`.
  - Row budget `ROUND_BUDGET/10` matches preset L=5 (`crates/stark-key/src/admission.rs`).
  - Range-statement `lo`, `hi` and residual limbs are canonical, so `to_field` comparisons are injective.
- **LogUp (item 5):** the grouped constraint `Π m·(t−s) − Σ mult_j Π_{j'≠j} m_j'`; the last-group target `s2next + is_last·Δ·(n·g)^{-1}`; the messages/claims accumulator with nonzero denominators; total == 0. Batch-wide checks (closure pairs, closure widths, forbidden memseg, unsegmented-ROM shards) run in `verify_batch` and again in `aggr_range_root`.
- **Binding (item 6):**
  - Kind 0 children are checked against `ixvm_vk_digest`, which in fixed mode is asserted equal to the compile-time DIGEST_0..7.
  - Kind 1 children are checked against `self_vk_digest` and must expose `[1, aggr_idx, allowed_digest(8), out(8)]` with the same `allowed_digest`. Since `allowed_digest` commits to `self_vk_digest` and `ixvm_vk_digest`, the binding propagates to grandchildren at any depth.
  - IxVM children must expose `[1, verify_idx, digest(8)]`.
  - Range leaf/join/root (shapes 10–12):
    - The leaf verifies shards `[lo, hi)` under challenges from the full preamble, whose bytes hash to `d`.
    - The join enforces the same `d`, adjacency (`lhi == rlo`), and that residuals add.
    - The root reloads the same preamble and checks `lo = 0`, `hi = k`, all batch-wide policy, balance, and the 10-word verify claim.
    - Tag `0x52` cannot collide with claim tags 228, 229 or 232.
  - Shape 17 binds `vkDigest = blake3(ext vk bytes)` and the exact external claim words `[1, entry, inputs ‖ outputs]`. The envelope matches the stated floors.
  - The bridge cert must be validator 3, unconditional, axiom-free, with the same spec and binding.
- **Advice (item 7):** every hint read (system bytes, claims, preimages, trees, paths, preambles, external VK, output) is digest-checked against a public input or a committed digest, and streams must be fully consumed (`Nil` matches).

## Coverage
- **Read in full:**
  - Native: verifier.rs (shape, after-challenges, OOD), batch.rs (preamble, pinning, shard, batch), the types.rs challenger and seed, system.rs observe_shape, fri_batching.rs verify/fold/open, lookup.rs constraint.
  - Circuit: Transcript, SystemDeserialize, ProofDeserialize, Pcs, Mmcs, StarkVerifier (verify_shard, verify_batch, ood_loop, row budget, selectors, unsegmented ROM), Recursion, Aggregate, FixedIxvmKey (decoder plus fixed verify path and overrides).
  - Aggregation.lean: 400–830 and 995–1500 (structural difference, context/axiom merge, range shapes 10–12, shape 17).
  - Formal: EndToEnd headline, ProgramPin predicates.
- **Skimmed:** Aggregation.lean 830–995 (discharge, cross and catalog shapes 13–16) and 1500–2048 (shape 18 eval discharge); Ix/Aggr/Protocol.lean; FormalKeys allowed-blob construction.
- **Not reviewed:**
  - `IxCCAiur/IxCCAiur/Compression/WireBridge/{FixedChild,StrictGap,Row11BufferBound}.lean`, `Refine/Aggr/`, `Refine/Lenient/`.
  - `Ix/Cert/Aggr/{Recursion,RecursionPcdDepth,MultiStarkAggrPcd,CompiledLeaf}.lean` theorem bodies.
  - `Ix/Cert/MultiStarkSource/*` mirrors.
  - Whether the two unsegmented-ROM detectors agree on the pinned keys (A10-recursion-2).
  - Shape 13–16 and 18 tree/set logic, checked only at the level of digest binding.
