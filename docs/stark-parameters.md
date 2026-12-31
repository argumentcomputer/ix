# STARK Parameters, Pure Protocol `v7` (128-Bit PQ QROM), and Concrete Endpoint Security

> **Protocol `v6` Retired in Ix 0.6.0:** Legacy Protocol `v6` ($\mathbb{F}_{p^3}$ + 32-byte BLAKE3-256 STARKs, `IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`, `mla=1` FRI, and legacy `v6` shrinker pins) has been retired and is rejected fail-closed across all active `ix` proving, aggregation, compression, verification, and wire-admission entry points. **Pure Protocol `v7`** ($\mathbb{F}_{p^5} = \mathbb{F}_p[X]/(X^5 - 3)$ + 64-byte `BLAKE2b-512` 128-bit PQ QROM, `mla=4, lfp=8` contractive `CDHZ25` recursion + `FixedIxvmKeyV7` + bound Option D2 `CertiWHIR` `v2` `< 512,000 B` / `< 500 KiB` Transparent `F9 04` & `< 560,000 B` / `< 550 KiB` `m=23` ZK `F9 05`) is the **SOLE** active STARK protocol in Ix 0.6.0.

### Active Pure Protocol `v7` Defaults (`INNER_ARITY16_DEFAULT`)

| Parameter | Active Pure `v7` Value | Scope |
| --- | --- | --- |
| Base field | Goldilocks $\mathbb{F}_p$, $p = 2^{64} - 2^{32} + 1$ (2-adicity $32$) | fixed |
| Extension field | $\mathbb{F}_{p^5} = \mathbb{F}_p[X]/(X^5 - 3)$, $p^5 > 2^{319}$ ($\approx 320.00$ bits) | fixed (`extension_degree = 5`) |
| Hash / Merkle / Transcript | 64-byte `BLAKE2b-512` (`B2M16`, 128-bit PQ QROM collision / preimage) | fixed |
| Protocol version | `7` (`v7` transparent `F9 00 00 06`; `v7-zk` hiding `F9 02 00 06`) | fixed (`protocol_version = 7`, key layout `8`) |
| FRI batching | `FriBatching::Tensor` (multilinear tensor batching) | fixed (`fri_batching = 1`) |
| `log_blowup` | `3` (rate $\rho = 1/8$, blowup factor $8$) | fixed (`INNER_ARITY16_DEFAULT`) |
| `max_log_arity` | `4` (arity-16 contractive `CDHZ25` FRI folding; `mla=1` retired fail-closed) | fixed |
| `log_final_poly_len` | `8` | fixed |
| `num_queries` | `187` | fixed |
| `query_proof_of_work_bits` | `28` | fixed |
| `commit_proof_of_work_bits` | `0` | fixed |
| `cap_height` | `0` (strictly singleton Merkle roots) | fixed |
| `stage_1_pinning` | `1` (mandatory Stage-1 OOD pinning before lookup challenges) | fixed |
| Outer compact compression | Bound Option D2 `CertiWHIR` `v2` (`F9 04` `< 512,000 B` / `< 500 KiB` Trans; `F9 05` `< 560,000 B` / `< 550 KiB`, `m=23` `~526–530 KiB` ZK; standalone `m=20` PCS `482–493 KiB`) | active Endpoint 1 |

`tools/formal-aiur.keys` pins the Pure `v7` parameters line (`parameters protocol v7 log_blowup 3 max_log_arity 4 log_final_poly_len 8 num_queries 187 query_pow_bits 28`) and the 5 Option 1A (`DOM_V7_VK_AUTH`) Pure `v7` verifying keys for `ixvm-a`, `ixvm-c`, `aggregation-v7`, `aggregation-v7-a`, and `aggregation-v7-c` (with `vk-b2m16`, `*-vk64`, and `*-zk-vk64` 64-byte digests; 21 aggregation shapes `0..20` incl. `k=4` QuadJoin Shapes `19`–`20`, verified 5/5 byte-equal by `CheckFormalKeys --check`). Any incoming legacy `v6` (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`, layout-6/7 `Fp^3` VKs, or `mla=1`) envelope or key is rejected fail-closed with an explicit retirement error. *(In Ix 0.6.0, bound Option D2 `CertiWHIR` `v2` Hop-3/Hop-4 wrapping (`F9 04` `< 512,000 B` Transparent / `F9 05` `< 560,000 B` `m=23` ZK) is wired end-to-end in `ix compress` and zero-FFI pure-Lean `ix verify` (`Ix.Cert.Whir.EnvelopeV2`), alongside `ix-prover whir-d2-compress` / `ix-prover whir-d2-verify` and zero-FFI pure-Lean `stark-export verify-v7 --tamper-test`; only legacy unbound `v1` PCS stubs and retired `v6` FFI shrinker stubs fail closed.)*

---

## Historical Reference: Retired Protocol `v6` Parameters and Wire Invariants

The sections below document the retired Protocol `v6` ($\mathbb{F}_{p^3}$ + 32-byte BLAKE3) parameter definitions and historical security derivations retained only for formal-audit cross-reference:

1. Retired Protocol `v6` and `v6-zk` parameters, wire format invariants, and
   the historical query-phase 128-bit classical floor.
2. FRI soundness estimation with `lake exe fri-security`.
3. A concrete security-bit calculation and comparison table across historical
   and active proof endpoints (**Active Endpoint 1: Pure `v7` + `CertiWHIR` ZK**;
   **Quarantined Endpoint 2: BLS12-381 Filecoin $2^{27}$ / EIP-2537** under
   `ix legacy`; **Retired Protocol `v6`** and **Removed Endpoint 3: BN254**),
   clearly separating Lean-4 kernel-certified properties from cryptanalytic
   literature estimates.
4. How to update parameters safely.

---

## Retired Protocol `v6` Parameters and Wire Invariants (Historical)

### Production Defaults

| Parameter | Production `v6` Value | Scope |
| --- | --- | --- |
| Base field | Goldilocks $\mathbb{F}_p$, $p = 2^{64} - 2^{32} + 1$ (2-adicity $32$) | fixed |
| Extension field | $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - X - 1)$, $p^3 > 2^{191}$ ($\approx 192.00$ bits) | fixed (`extension_degree = 3`) |
| Protocol version | `6` (`v6` transparent; `v6-zk` hiding PCS) | fixed (`protocol_version = 6`) |
| FRI batching | `FriBatching::Tensor` (multilinear tensor batching) | fixed (`fri_batching = 1`) |
| `log_blowup` | `2` (rate $\rho = 1/4$, blowup factor $4$) | varies (`1..=4`) |
| `num_queries` | `128` | varies (per-`log_blowup` floor) |
| `query_proof_of_work_bits` | `20` | varies (`0..=32`) |
| `commit_proof_of_work_bits` | `0` | varies (`0..=32`) |
| `max_log_arity` | `1` (binary FRI folding) | fixed by adapter & recursive verifier |
| `log_final_poly_len` | `0` (constant final polynomial) | fixed |
| `cap_height` | `0` (strictly singleton Merkle roots) | fixed |
| `stage_1_pinning` | `1` (mandatory Stage-1 OOD pinning before lookup challenges) | fixed (production `v6` requires `1`) |

The canonical Rust source is `aiur::trace::stark::Parameters::DEFAULT`
(`crates/aiur/src/trace/stark.rs`), shared by `ixvm-proof`, `stark-verifier`,
`ix-prover`, `stark-shrinker`, and the compression pipeline. Lean mirrors it in
`Ix/Aiur/Parameters.lean` (`Aiur.defaultCommitmentParameters`,
`Aiur.defaultFriParameters`, and the `v6` floor constants), and the Rust test
`lean_mirror_matches` enforces exact parity between the two files.

At `Parameters::DEFAULT` (`log_blowup = 2, num_queries = 128, commit_pow = 0, query_pow = 20`),
the FRI **query term** is as follows. This is one term of the soundness error, not
a soundness level (a level is the weakest term; with the shipped 32-byte digest the
hash term alone is about 128 bits), and these are estimates: no machine-checked
theorem covers the shipped Rust `multi-stark` `v6` verifier (see
[what is Lean-certified](#lean-4-kernel-certified-properties-vs-cryptanalytic-literature-estimates)).

- **142.24 bits** finite-$m$ ($m = 16$) Johnson list-decoding query term
  (conservative integer lower bound `142_240` millibits,
  exact $-\!128 \log_2((33/32)\cdot 2^{-1}) + 20 = 142.32$ bits; the margin above 128
  bits is in this term only),
- **106.78 bits** provable unique-decoding (UD) query soundness (integer floor `106_784` millibits;
  exact $106.79$ bits),
- **276 bits** ethSTARK conjectured query soundness ($2 \cdot 128 + 20$).

### Protocol `v6` Cryptographic & Structural Binding

1. **Cubic extension field ($\mathbb{F}_{p^3}$):** Legacy `v5` used the quadratic
   extension $\mathbb{F}_{p^2}$ ($p^2 < 2^{128}$), where DEEP, ALI, LogUp, and
   Johnson batching lost $\log_2(\text{instance size})$ from 128 bits and capped
   recursive proofs around 80–92 bits regardless of query count. Upgrading to
   $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - X - 1)$ raises field entropy to
   $p^3 > 2^{191}$ ($\approx 192$ bits), giving $> 63$ bits of algebraic
   headroom for traces up to $2^{28}$ rows. Irreducibility of $X^3 - X - 1$ over
   $\mathbb{F}_p$ is kernel-certified in Lean
   (`Ix.Cert.Compression.StarkShrinkerZk.Fp3Model.cubicTrinomial_no_root`,
   `CertiFri.P3`).
2. **`FriBatching::Tensor`:** Protocol `v6` mandates multilinear tensor FRI
   batching (`fri_batching = 1`). Legacy power/Horner batching (`0`) is rejected
   fail-closed by `stark_key::from_bytes`, `multi-stark`, and the Lean formal
   profiles.
3. **BLAKE3 `derive_key` domain separation:** Every hash role uses BLAKE3's
   native keyed derivation mode (`DERIVE_KEY_MATERIAL = 64`) with pairwise
   distinct precomputed 8-word context keys:
   - `v6` transparent domains: `multi-stark/v6/merkle/leaf`,
     `multi-stark/v6/merkle/compress`, `multi-stark/v6/transcript/single`,
     `multi-stark/v6/transcript/batch`, `multi-stark/v6/vk`.
   - `v6-zk` hiding domains: `multi-stark/v6-zk/merkle/leaf`,
     `multi-stark/v6-zk/merkle/compress`, `multi-stark/v6-zk/transcript/single`,
     `multi-stark/v6-zk/transcript/batch`, `multi-stark/v6-zk/vk`, plus
     `multi-stark/v6-zk/preprocessed-salt` for deterministic preprocessed leaf
     salting.
   - All 11 domains (including retired unkeyed `plain` / `v5`) are proved
     pairwise distinct in Lean (`CertiFri.P3.Blake3Domain.mode_injective`,
     `v6Zk_keyWords_ne_nonZk`, `Ix.Cert.Compression.StarkShrinker.Blake3Domain.*`).
4. **`vk_digest`, `stage_1_pinning`, and key header binding:** The dense `stark-key` v6 wire format
   (`crates/stark-key/src/lib.rs`) writes the key layout version `7`
   (`KEY_LAYOUT_VERSION`: the Protocol v6 header with the pinning flag; keys of
   the earlier layout `6`, without the flag, are rejected; the version is bound
   neither into `vk_digest` nor into the challenger seed),
   `extension_degree = 3`, `fri_batching = 1`, the 32-byte `vk_digest`
   (`BLAKE3 derive_key("multi-stark/v6/vk")` over all compiled circuits), and
   all seven commitment/FRI parameters into the header, followed by the
   stage-1 pinning flag (an eighth `u16`). CertiFRI's raw wire decoder
   represents flag 0 or 1 in `KeyParams.stage1Pinning`. The Rust decoder,
   recursive circuit and production Lean key checks (`Pinned.keyOk` and
   `StarkKey.validateV6`) require 1, including for a one-shard hop. Decoding
   recomputes `vk_digest` and rejects mismatches fail-closed. `multi-stark`
   seeds the Fiat–Shamir transcript with the protocol tag, parameters
   (including the pinning flag), and `vk_digest`, so a proof produced under any
   other parameters, pinning mode, or circuits fails verification. Under
   pinning, after absorbing the preamble the batch transcript samples a pinning
   point `z₀ ∈ Fp^3`, absorbs the claimed Stage-1 (fixed + main) evaluations at
   `z₀`, and then samples `(β, γ)`, opening Stage-1 and active preprocessed
   traces at `[ζ, ζ·g, z₀]`. This closes Johnson-regime multi-shard field-balance
   LogUp without `L^(#circuits · S)` blowup. The integer memo step uses the
   verified demand-slot budget below `2^63` and the linked program's semantics.
   The aggregation program pins the IxVM and aggregation key digests, binding
   every recursive step.
5. **Exact `MerkleCap` root counts:** Production keys fix `cap_height = 0`
   (singleton Merkle roots). Every Ix acceptance path and every formal Aiur in-circuit
   verifier (`Mmcs::mmcs_verify_multi`, `ProofDeserialize::read_merkle_cap_at`,
   `SystemDeserialize::read_opt_commit`, `StarkVerifier::{cap_onto, snoc_cap, header_onto}`,
   `Aggregation::aggr_read_header`) enforce strictly singleton (`len == 1`)
   `MerkleCap` payloads on preprocessed, stage-1, stage-2, quotient, FRI
   commit-phase, and shard-header commitments, rejecting extra roots or
   out-of-range cap indices fail-closed. In the `multi-stark` library itself,
   `cap_height > 0` is permitted only with exact LDE cap-length verification
   (`verify_merkle_cap_len`), and test-only `from_bytes_below_floor` validates
   exact LDE cap length `1 << cap_height.min(max_prep_log + log_blowup)`.
6. **`v6-zk` hiding PCS (Endpoint 1b, `--mode stark-zk`):** Adds 32-byte
   per-leaf BLAKE3-CTR salting (`ZK_LEAF_SALT_BYTES = 32`, binding
   both `(row, salt)`), $2\times$ interleaved odd-coset witness blinding
   $T(X) = T_0(X) + (X^N - 1)\,b(X)$ preserving evaluations on $H_N$,
   half-stride telescoping blinded quotient slicing, mandatory base-field
   randomizer width $W_R \ge 4$ (ensuring the 4-element tensor basis
   $\{1, r_0, r_1, r_0 r_1\}$ spans $\mathbb{F}_{p^3}$ over $\mathbb{F}_p$ with
   failure probability $\le 2/p^2 < 2^{-126}$, whereas $W_R = 3$ fails with
   probability $\ge 1/p > 2^{-64}$), blinded interior LogUp accumulators, trace
   height $N \ge \operatorname{next\_pow2}(2Q + 2D)$ with
   $\log_2 N + 1 + \text{log\_blowup} \le 32$, quotient degree check
   `zkQuotientDegree d ≤ 2^log_blowup`, and a standalone 1-circuit layout that
   avoids cleartext `MEMSEG` count leakage
   (`Ix/Cert/Compression/StarkShrinkerZk.lean`).
7. **Stage-1 pinning of multi-shard batches** (`multi-stark`
   `ProofConfig::stage_1_pinning`, CertiFRI `CertiFri/Stark/Pinned.lean`,
   CertiFRI and its Rust `multi-stark` dependency both pinned at `64a17ec8`).

   *Protocol.* After the batch preamble (system shape, fixed commitment,
   every shard header, the batch messages) the transcript squeezes one
   out-of-domain point $z_0 \in \mathbb{F}_{p^3}$ without absorbing it back.
   The prover claims, for every shard and every active circuit, the values at
   $z_0$ of the circuit's fixed columns (if it has a fixed trace) and of its
   main columns; they are absorbed as extension elements (by shard, active
   circuit, fixed then main columns, no lengths) before the lookup challenges
   $\beta, \gamma$ are drawn, and every shard forks from that one shared batch
   transcript. Each shard's opening proof opens every active main matrix and
   every active fixed matrix at $z_0$ as well, with the claimed values; the
   verifier rejects $z_0 = 0$ and a $z_0$ on an active trace domain or on the
   committed coset of the shard. On the wire the values follow the shard
   proofs (`BatchProof::pinned`, `Vec<Vec<Vec<Challenge>>>`, empty without
   pinning). The flag is in the verifying key (item 4) and seeds the
   challenger (one more `u64`, `1`, after the seven parameters). The range
   recursion binds a batch by `preamble ‖ pins`
   (`stark_key::range::preamble_bytes`), since both fix the challenges. The
   prover evaluates a retained shard from its committed stage 1 and hands
   those values to its opening (`System::batch_pins`); a shard regenerated
   in round two is supplied once more between the rounds to be evaluated at
   $z_0$, and its opening checks the values against its commitment.

   *Why.* Beyond the unique-decoding radius a committed stage-1 matrix can lie
   close to several codewords, and the shards of a batch fork after
   $\beta, \gamma$. Without pinning a prover can choose, shard by shard and
   after $\beta, \gamma$, which codeword each shard follows and solve the one
   balance equation of the batch as a subset sum: at `(2, 128, 0, 20)` with
   more than about 64 shards that costs about $2^{115}$ (CertiFRI
   `docs/multi-circuit-johnson-balance.md`). Pinning fixes one codeword per
   shard and circuit before $\beta, \gamma$.

   *Which systems are pinned.* The IxVM, recursive verifier, aggregator and
   CompressWrap hop all use pinned batch keys. A normalized one-shard
   CompressWrap proof uses the same pinned protocol as a multishard batch.
   `WideBackend` preserves its row backend's pinning flag for the Lean-exported
   wrapper. The recursive circuit and the Rust key decoder require flag 1.
   Standalone single-proof backends and the shrinker's v6 and v6-zk outer
   single proofs use their separate proof format. Multi-stark's single-proof
   protocol requires an unpinned system.

   *The generic unpinned-batch rule.* The underlying unpinned model permits
   a single shard. A batch with multiple shards requires both
   - the key's parameters reach `128.000` unique-decoding query bits,
     `ud_millibits(log_blowup) · num_queries + 1000 · query_pow_bits ≥
     128000`, and
   - the key's two lookup rounds hold at `2^16` shards with list size
     `L = 1` (the `β`, `γ` rounds of `Admissible.numericOk` at the Aiur
     bounds): with `items = 2^16 · (1 + 2^maxLogDegree · lookups) + 2^17`,
     `maxLogDegree = 32 − log_blowup` (the Lean verifier counts at its
     unpinned cap `31 − log_blowup`, a weaker condition), `lookups` the lookups of all
     circuits and `len = max(3, longest lookup message)`,

         2 · items ≤ B   and   2 · items · len ≤ B,

     `B = ⌊3p³ / 2^130⌋ = 13835058045618487300`.

   The in-circuit verifier (`StarkVerifier::assert_unpinned_shards`), the
   Lean verifier (`Ix.Cert.MultiStark.unpinnedShardsOk`) and `stark_key`
   (`stark_key::security::check_unpinned_batch`, used by
   `admission::check_batch` and the prover's planner) enforce this same rule.
   CertiFRI proves the unpinned one-shard batch sound
   (`soundness_verifyBatchTensorPrunedSpongeJ1_v6_569`, `B.shards = 1`,
   `maxLogDegree + 2 ≤ 31`); within the unique-decoding radius the codeword
   is unique, the list size is `1`, and the lookup rounds above bound the
   batch at any number of shards up to `2^16`. This model supplies the
   unpinned controls in the cross-language budget tests. Recursive inputs are
   checked for the pinning flag when the key is read.

   *Height caps.* The largest log trace height is `32 − log_blowup` for a key
   with the flag, `31 − log_blowup` for one without (multi-stark
   `v6_max_log_degree`, CertiFRI `unpinnedMaxLogLdeHeight`: the one-shard
   theorems reach 128 bits only for evaluation domains of at most `2^31`
   points), and `31 − 1 − log_blowup` for a hiding (`v6-zk`) system, whose
   traces are committed on a domain twice as large (multi-stark
   `v6_zk_max_log_degree`). The Rust shape checks
   (`check_system_shape`, `validate_preamble_with`, the hiding backend and the
   outer shrinker backend) and the Lean verifier
   (`StarkSystem.unpinnedMaxLogDegree`) enforce these caps. The in-circuit
   verifier's `StarkVerifier::log_degree_ok` deliberately differs: it accepts
   every log height up to `32`, looser than these caps. Narrowing it would
   change the digests of the recursive verifier and aggregation programs and so
   every key pinned on them; a proof over a cap is rejected by the Lean and
   Rust verifiers of its key, not by the circuit.

   *Row budgets.* The pinned soundness theorem bounds the rounds that grow
   with the batch through the rows its headers state
   (`Admissible.rowBudgetOk`): over the pairs (shard, active circuit),
   `Σ 2^logDegree ≤ rows` and `Σ 2^logDegree · lookups(circuit) ≤ lookupRows`.
   They enter three rounds: $z_0$ with `C(5,2) · rows` points, and the lookup
   rounds with `2 · items` and `2 · items · len` points,
   `items = S · C + lookupRows + M`, each at most
   $B = \lfloor 3p^3 / 2^{130} \rfloor$. Ix fixes the bounds of a key's
   profile at `S = 2^16` shards, `C = 1` claim per shard, `M = 2^17` closure
   messages and `len = max(3, longest lookup message)`, and takes the
   largest budgets:

       rows       = ⌊B / C(5,2)⌋ = 1383505804561848730
       lookupRows = ⌊B / (2 · len)⌋ − (S + M)

   A key is accepted under pinning when it passes `System.admissible`,
   `Admissible.pinningOk` at `L = 5` and those bounds, and
   `Admissible.mainWidthOk` (`stark_key::admission::admission`). A key
   without pinning passes `System.admissible` and `Admissible.numericOk` at
   `L = 5` on one shard without messages (CertiFRI `Profile.oneShard`), or at
   `L = 1` on the full bounds when it reaches 128 unique-decoding bits. The
   number of shards a batch may have follows from the budgets and the heights
   its headers state, never from the largest supported trace height.
   An earlier IxVM-A artifact (`d3e932a7…`; the pinned `ixvm-a` is `cb9e77c9…`, also
   247 circuits, and the default IxVM-C artifact has 560) has 247 circuits, 3,871 lookups and a longest
   lookup message of 140 field elements. Its lookup-row budget is
   49,410,921,591,297,989. A shard with every circuit at `2^23` rows accounts
   for 32,472,301,568 lookup rows, so this check admits at most 1,521,632 such
   shards. With the fixture’s fixed tables at their own heights, the row and
   lookup budgets admit 1,526,339 shards (`ixvm_budgets`). The prover also
   enforces the `2^16` shard cap and `MAX_BATCH_ROWS = 2^39`, which weights
   rows by vectorization lanes for the depth pass.

   *Where each verifier enforces it.*
   - Rust, multi-stark: a decoded pinned key carries its row budgets in its
     configuration (`with_batch_row_budget`, set by `stark_key::from_bytes`
     and by every pinned Aiur backend), and `System::verify_batch` rejects a
     preamble over them, values at $z_0$ under an unpinned key, and missing or
     misshapen values under a pinned one.
   - Rust, Aiur (`batch::validate_preamble`, used by `Backend::verify_batch`,
     `VerifyingKey::verify`, `WideBackend::verify_batch`, the
     `CompressWrap` root check and the shrinker's inner-proof check):
     `stark_key::admission::check_batch`, which for a pinned key requires key
     acceptance and the row budgets, and for an unpinned key the
     unpinned-batch rule. `stark-shrinker`'s `shrink` runs the same check
     before the recursive verifier executes.
   - Rust, prover: plans only batches within the budgets and the
     unpinned-batch rule (`Backend::plan_within_budget` for the in-process
     planner, the shard shapes for streamed layouts and `prove_streamed`), so
     it fails before proving instead of producing a batch every verifier
     rejects.
   - In-circuit (`MultiStark` Aiur verifier, the aggregation envelope and the
     range root) and the Lean wrapper (`Ix.Cert.MultiStark`): the same
     rules; see those modules. `crates/stark-verifier/tests/recursive_pinned.rs`
     runs the exported recursive verifier on the wire fixtures
     (`IX_RECURSION_TEST_ARTIFACT`).
   - Cross-language vectors: `Tests/Fixtures/MultiStark/admission`
     (`vectors.txt`: each key's budgets and acceptance; `batches.txt`: row
     sums and the batch verdict, including batches over the lookup-row budget
     and over the largest trace height, and unpinned batches of one and two
     shards, including `unpinned_ud_160_wide`, which reaches `128`
     unique-decoding bits but whose lookup rounds exceed the budget). `Tests/Fixtures/MultiStark` holds pinned wire fixtures (the
     two-circuit system, `two_shard`, `prep_first`, `memseg_two_shard`,
     `single_no_prep`). The `unpinned_two_shard` key has native proofs for
     one and two shards. Production recursive verification rejects both.

   *The statement of a batch.* Claims and batch messages both enter the
   lookup sum, so a batch proves balance against them only once the verifier
   fixes both (CertiFRI `Profile.verifyBytesPinned vk claims messages proof`,
   multi-stark `System::verify_batch_statement`). An Aiur batch's messages
   are the `MEMSEG` closure pairs of the memory segments the execution used;
   their boundaries depend on the execution, so no caller can compute them.
   Every verifier therefore takes the proof's own messages, admits them by
   the closure-pair policy (`validate_preamble`, `Pinned.messagesOk`,
   `assert_closure_pairs`), and verifies the batch against exactly those:
   Rust through `verify_batch_statement`, the Lean wrapper through
   `Pinned.proofMessagesBytes` (`Pinned.verifyBatchBytesPinnedWith` takes
   caller-fixed messages), the in-circuit verifier by reading them from the
   proof. The Aiur profile runs no statement checks (CertiFRI
   `Profile.statementChecks`, `Model.statementOk`: every claim and message on
   a channel of the key with its arity): they serve only the integer-balance
   statements below, which no Aiur key meets, and a claim of an entry function
   whose call lookup is merged into a function group has a non-constant tag,
   so the check is not known to pass on honest IxVM statements.

   *Which soundness statement applies.* The main statements are CertiFRI's
   field-balance statements for generated keys
   (`verifyBytesPinned_soundness_v6_569_keyed_plain_field` for keys with fixed
   traces, `_noFixed_plain_field` for keys without; Ix
   `Pinned.soundness_verifyBatchBytes_pinned_keyed_field`, `_noFixed_field`,
   every accepted key being of one of the two kinds, `Pinned.keyOk_cases`).
   They conclude `BatchStatementHoldsFieldPlain`: fixed columns equal to the
   key's fixed traces, every constraint on every row, and lookup balance in
   the field by fingerprint polynomial across all shards, with a leading term
   `5 (Q + 2 N_T + N) / 2^128` independent of the shard bound. They are about
   the Aiur profile the verifier runs, and their key checks are `Pinned.keyOk`,
   `Pinned.keyedBaseOk` (template `Key.check`, `admissible`, `pinningOk`,
   `mainWidthOk`) and `Pinned.keyedPlainOk` (`constraintsPlainOk`: no
   constraint reads the lookup trace or a public value), which the IxVM,
   recursive verifier and aggregation keys pass. Under the weight check
   `Pinned.keyedWeightOk` (`Model.balanceKeyOk'`, a separate check outside the verifier)
   and batch messages of multiplicity `±1`, the field balance becomes a count
   over the integers by fingerprint polynomial
   (`Pinned.tableBalanceFp_of_field`) and integer balance of the messages up
   to trailing zeros (`Pinned.intBalancedTrim_of_field`): grouped circuits pad
   the call of a short function with zeros up to the arity of the group, so a
   message and the same message followed by zeros are counted as one.

   The integer-balance statements (`Pinned.soundness_verifyBatchBytes_pinned_keyed`,
   `_noFixed`) conclude balance message by message, but need
   `Pinned.keyedBalanceOk` (`Model.balanceKeyOk`: one arity per channel tag
   and a constant tag on every lookup), which the IxVM, recursive verifier and
   aggregation keys fail (call channel `1` with one arity per function, ROM
   channel `2` with one per width, function groups' lookups with a
   non-constant first argument). The fixed-key statement
   (`Pinned.soundness_verifyBatchBytes_pinned_v6_569`), with leading term
   `(S + 11)(Q + N) / 2^128`, applies to every accepted key under
   `Pinned.keyOk` alone.

   *Which verifier runs.* For IxVM and aggregation batch proofs, default
   `ix verify` requires `Pinned.ixVerifyAccepts`, the Rust verifier and
   `PinnedVerifier.verifyBytesPinnedProduction` to accept.
   `Pinned.ixVerifyAccepts` runs `Ix.Cert.MultiStark.verifyBatchBytes` with
   the key hypotheses of the soundness statements. The `--rust-verifier`
   flag (moved to `ix dev verify`) selects the Rust verifier alone. The generated-key
   statements take the fixed traces as a hypothesis: `Ix.Cert.MultiStark.FixedTables`
   computes them from the compiled program and `fixedCheck` checks that the
   key commits to them.

---

## Enforced Security Floor

`stark_key::security::check` (`crates/stark-key/src/security.rs`) and its Lean
mirror `Aiur.meetsSecurityFloor` (`Ix/Aiur/Parameters.lean`) enforce a
**query-phase heuristic floor** at a finite-$m$ ($m = 16$) literature radius.
These boolean checks do **not** bound commit-phase, batching, DEEP, LogUp, or
hash terms, do not depend on instance size, and do **not** imply the hypotheses
of any Lean soundness theorem (for example, the floor admits `q ≥ 101 / 66 / 53`
at `lb = 2 / 3 / 4` and `qpow ∈ 0..=32`, whereas `CertiFRI` `64a17ec8`'s packaged
unconditional tensor Johnson theorems require `lb = 2, q ≥ 128, qpow = 20` or the
shipped Endpoint 1 profiles `(4, 58, 0, 28)` / `(4, 55, 0, 30)`, plus the runtime
`tensorCapOk` guard `kCol + kOpen ≤ 32 ∧ logMaxHeight ≤ 32` and explicit
system-size bounds below). They reject any key or backend that fails
**any** of the following simultaneous conditions:

- **Fixed structural parameters:** `cap_height == 0`, `log_final_poly_len == 0`,
  `max_log_arity == 1`, `log_blowup ∈ 1..=4`, `num_queries ≥ 1`.
- **Proof-of-work ceiling:** `commit_proof_of_work_bits ≤ 32` and
  `query_proof_of_work_bits ≤ 32` (grinding cannot substitute for queries).
- **Per-`log_blowup` minimum query floor:**
  `log_blowup = 1 → 211`, `2 → 101`, `3 → 66`, `4 → 53` queries.
- **Conjectured query floor:**
  `log_blowup · num_queries + query_pow ≥ 220` bits.
- **Provable unique-decoding (UD) query floor:**
  `ud_millibits_per_query(log_blowup) · num_queries + 1000 · query_pow ≥ 80,000`
  millibits (`80.000` bits), where `ud_millibits_per_query` is a conservative
  integer lower bound on $-1000 \log_2((1 + 2^{-\text{log\_blowup}})/2)$:
  `415 / 678 / 830 / 912` mbit/q for `log_blowup = 1 / 2 / 3 / 4`. This blocks
  deceptive high-blowup / low-query configurations such as `(4, 55, 0, 0)`
  (220 conjectured bits, but only 50.2 UD bits).
- **Finite-$m$ ($m = 16$) Johnson list-decoding query floor:**
  `(500 · log_blowup - 45) · num_queries + 1000 · query_pow ≥ 128,000`
  millibits (`128.000` bits), accounting for the finite-$m$ proximity slack
  $1000 \log_2(1 + 1/(2m)) = 1000 \log_2(33/32) \approx 44.39 \le 45$ mbit/q
  (`455 / 955 / 1455 / 1955` mbit/q for `log_blowup = 1 / 2 / 3 / 4`). This
  rejects the retired `v5` default `(2, 100, 0, 20)` (115.5 Johnson bits).

Strict 128-bit query-phase validators (`stark_key::security::{check_128_ud, check_128_johnson}`
and `Aiur.meetsSecurityFloor128{Ud,Johnson}`) additionally check
`extension_degree ≥ 3` and `protocol_version ≥ 6`; `check_128_ud` raises the
UD query floor to `128.000` bits with per-`log_blowup` query floors `232 / 142 / 116 / 106`
(e.g., `(2, 160, 0, 20)` achieves `128.480` UD bits). In production only `check`
runs; `check_128_ud` and `check_128_johnson` run in tests only, and neither is a
hypothesis of any soundness theorem.

Building any production backend (`Backend::new`, `for_batch`,
`for_batch_verification`, `for_batch_on_device`) and decoding any production key
(`stark_key::from_bytes`, `aiur::trace::stark::VerifyingKey::from_bytes`) runs
this check unconditionally. Test-only helpers `from_bytes_below_floor` and
`Backend::for_batch_below_floor` are `#[doc(hidden)]` and must never decode or
build keys trusted by a verifier.

---

## Computing FRI Soundness with `fri-security`

`lake exe fri-security` (`Scripts/FriSecurity.lean`, `Ix/Aiur/FriSecurity.lean`)
computes every soundness term of a FRI-based STARK instance across six models,
defaulting to Protocol `v6` multilinear tensor batching (`FriBatching::Tensor`,
`kCol + kOpen` challenges when `extension_degree ≥ 3` and `protocol_version ≥ 6`)
and supporting `--batching powers` for legacy `v5` Horner comparison:

1. **`CertiFRI proven UD`:** Matches the exact Lean-verified theorems in
   `CertiFRI` `64a17ec8`: under `FriBatching::Tensor` (`PcsSoundTensor.pcsErrTensor`,
   `Tensor2DMCA`), linear batching $(k_{\text{col}} + k_{\text{open}})(1+\delta)|D|/|K|$
   and folding $(1+\delta)|D|/|K|/2^{\text{commitPow}}$ (under `--batching powers`,
   the legacy Horner quadratic Berlekamp–Welch bound), with `DecodeMarginOff`
   $2\delta + \rho + 1/|D_{\min}| \le 1$, off-domain DEEP
   $2|D| + \max(\text{degreeTerm}, (q+1)k)$, and LogUp `(W + 2) · L / |K|`.
2. **`CertiFRI proven Johnson`:** Matches `CertiFRI` `64a17ec8`'s unconditional
   Tier-2 `BatchedLineListCA` (`tensor2DMCA_johnson_of_curveListCA`, linear
   $(k_{\text{col}} + k_{\text{open}})$ batching over `CurveListCAProof.curveListCoeff`)
   plus `GoldilocksExt3JohnsonStark` DEEP-ALI list-decoding constraint soundness
   with a separate field-balance theorem under stage-1 pinning.
3. **`unique decoding`:** BCHKS25 Corollary 1.4 linear unique-decoding bound
   (`p3-security` / `soundcalc` UDR), using `kCol + kOpen` multilinear batching
   for `tensor` or `nf - 1` for `powers`.
4. **`Johnson, BCHKS25`** and **`Johnson, DKT26`:** Proven list-decoding bounds
   over $\mathbb{F}_{p^3}$ using exact BCHKS25 Theorem 4.2 multilinear batching
   $\varepsilon_{\text{lin}} \cdot (k_{\text{col}} + k_{\text{open}})$ for `tensor`
   (matching `soundcalc` JBR; or $\varepsilon_{\text{lin}} \cdot (n_f - 1)$ under
   `--batching powers`), including $-\log_2(\text{list size})$ on ALI, DEEP,
   and LogUp.
5. **`conjectured (2025/2010)`:** ethSTARK / proximity-gap conjecture.

Usage:

```sh
target/release/stark-verifier statistics key.bin proof.bin > stats.json
# Or derive production Endpoint 1 circuit statistics directly from aggregate.ixa + root-layout.ixl:
cargo run --release --locked -p stark-shrinker --features parallel --example ep1_statistics -- \
  aggregate.ixa crates/proof-compression/verifying-keys/0.6/root-layout.ixl > ep1.json
lake exe fri-security stats.json
lake exe fri-security stats.json --table \
  --parameters 2,128,0,20 --parameters 2,128,0,28 \
  --parameters 2,160,0,20 --parameters 3,78,0,20 --parameters 4,66,0,20
# Compare Protocol v6 tensor batching (default) vs legacy v5 Horner power batching:
lake exe fri-security stats.json --digest-bytes 64 --batching tensor
lake exe fri-security stats.json --digest-bytes 64 --batching powers
# CI-style gate: shipped 32B BLAKE3 is hash-limited at 127.71 bits (`3N^2/(2*2^256)`),
# so require >= 127 bits for 32B digests or >= 128 bits with `--digest-bytes 64`
lake exe fri-security stats.json --regime johnson --require-min-bits 127
lake exe fri-security stats.json --digest-bytes 64 --regime johnson --require-min-bits 128
lake exe fri-security stats.json --digest-bytes 64 --regime proven-johnson --require-min-bits 128
```

It also accepts `fri_sizing --statistics outer-vk.bin` and `--instance
LOG_TRACE,COLUMNS,CONSTRAINTS,MAX_DEGREE,LOOKUP_ROWS,LOOKUP_WIDTH`.

### Representative Protocol `v6` ($\mathbb{F}_{p^3}$, `FriBatching::Tensor`) Soundness (`fri-security`)

Evaluated on the representative recursive-verifier-scale instance ($2^{22}$ rows,
1,800 batched columns, 3,500 constraints, max degree 5, 367M lookup rows, lookup
width 24) with `extension_degree = 3` ($\mathbb{F}_{p^3}$, ~192-bit field) and
Protocol `v6` `FriBatching::Tensor` (`--batching tensor`, default):

| Profile `(lb, q, cpow, qpow)` | Conjectured query | `CertiFRI` proven UD (64B) | `CertiFRI` proven Johnson (64B) | Johnson (BCHKS25 / DKT26) — 32B BLAKE3-256 (classical) | Johnson (BCHKS25 / DKT26) — 64B BLAKE2b-512 (classical; digest not shipped) | Conjectured (64B) | Floor status |
| --- | ---: | ---: | ---: | --- | --- | ---: | --- |
| `(2, 100, 0, 20)` *(retired `v5`)* | 220 | 87.81 (query) | 118.79 (query) | 119.76 / 119.76 (query) | 119.76 / 119.76 (query) | 158.85 (lookup) | **Rejected** (`115.5b` $m\!=\!16$ Johnson $< 128$) |
| **`(2, 128, 0, 20)` *(v6 default)*** | 276 | 106.79 (query) | **136.08** (query) | **127.71 / 127.71** (collision) | **141.94 (query) / 145.43 (batching)** | 158.85 (lookup) | **Admitted** (`142.24b` $m\!=\!16$ Johnson) |
| `(2, 128, 0, 28)` *(inner pow=28 cand.)* | 284 | 114.79 (query) | **138.68** (batching) | **127.71 / 127.71** (collision) | **145.76 / 149.43 (batching)** | 158.85 (lookup) | **Admitted** (`150.24b` $m\!=\!16$ Johnson) |
| `(2, 160, 0, 20)` *(strict UD-128)* | 340 | **128.49 (query)** *(127.71 @ 32B)* | **143.20** (batching) | **127.71 / 127.71** (collision) | **151.15 / 153.62 (batching)** | 158.85 (lookup) | **Admitted** (`128.48b` UD, `172.80b` Johnson) |
| `(3, 78, 0, 20)` *(retired v1 shrinker default)* | 254 | 84.75 (query) | **131.51** (query) | **127.71 / 127.71** (collision) | **135.08 / 136.68 (query)** | 158.85 (lookup) | **Admitted** (`133.49b` $m\!=\!16$ Johnson) |
| `(4, 66, 0, 20)` *(retired v1 shrinker compact)* | 284 | 80.23 (query) | **137.32** (query) | **127.71 / 127.71** (collision) | **143.50 (batching) / 146.85 (query)** | 158.85 (lookup) | **Admitted** (`149.03b` $m\!=\!16$ Johnson) |

Switching `fri-security` from legacy power batching (`--batching powers`, which
reported 138.02 / 141.91 at `(2, 128, 0, 20)` and 135.26 on the 247-circuit IxVM
leaf) to Protocol `v6`'s actual `FriBatching::Tensor` multilinear bound recovers
the **5–11 bits** previously understated in the batching round (raising BCHKS25
totals by +3.9–6.7 bits and bringing `fri-security` into ≤ 0.3-bit agreement with
`soundcalc` JBR across every production layer).

The two shrinker rows above are the retired v1 (`.ixa`) shrinker's profiles. The
shipped Endpoint 1 (`IXSTARK6` v3, `ix compress --mode stark|stark-zk`) has three outer
profiles (`crates/stark-shrinker/src/params.rs`): `(4, 55, 0, 30)`
`ULTRA_COMPACT_400KB_ZK` (`--profile compact`, the default), `(4, 58, 0, 28)` `COMPACT_400KB_BALANCED`
(`--profile balanced`) and `(4, 62, 0, 24)` `COMPACT_400KB_FAST`
(`--profile fast`), each with `cap_height = 0`, 8-ary folding
(`max_log_arity = 3`) and a $2^8$-coefficient final polynomial. Their floors
(137.53b / 141.39b / 145.21b Johnson, 80.16b / 80.90b / 80.54b UD, from the
comments on those constants) count the FRI query phase only. `CertiFRI` `64a17ec8` proves multi-arity (2/4/8-ary) Lean-model FRI/STARK
soundness—including Tier-2 unconditional `BatchedLineListCA`, `c = 3/2` sponge
chaining, and DEEP-ALI Johnson STARK constraint soundness—at these exact shipped
profiles (`compact400KBBalanced` and `ultraCompact400KBZk`) across all shapes
with `kCol + kOpen ≤ 32` and `logMaxHeight ≤ 32`. The theorems that apply them
to Ix's Lean outer verifier are in `Ix/Cert/MultiStark/OuterSound.lean` and
`OuterZkSound.lean` ([security.md](security.md)). No machine-checked theorem
covers the shipped Rust verifier binary or the shrinker's prover.

### Dual Measurement on Real Production Artifacts: `soundcalc` (Interactive JBR/UDR) vs. Non-Interactive ROM

To compare directly with peer zkVMs on the Ethereum Foundation's 2026 reporting
bar while also accounting for Fiat–Shamir hash collisions, the table below scores
every layer of the Protocol `v6` pipeline as pinned when the tables were taken using both:

- **`soundcalc`** (unchanged upstream `soundcalc` `aa65454`, interactive
  round-by-round UDR and BCHKS25 multilinear JBR, **no** hash-collision term —
  identical rules to ZisK 1.4.0-α, Venus 0.1.6, Pico 3.1.1, and SP1 6.1), and
- **`fri-security` (`FriBatching::Tensor`) + non-interactive ROM (`c = 3/2`)**,
  combining interactive round error $\varepsilon_{\max}$ with the incremental-sponge
  collision bound $\Pr[\text{forge}] \le N\varepsilon_{\max} + \frac{3}{2} N^2 / 2^{8d}$
  (solving $N\varepsilon_{\max} + \frac{3}{2}N^2 / 2^{8d} = 1$ for $\log_2 N$ at
  both shipped 32B BLAKE3-256 and unshipped 64B BLAKE2b-512).

**Shapes measured on earlier artifacts.** None of the artifact or key digests in this
section is a current pin in `tools/formal-aiur.keys` (`ixvm-a` `fb6c954f…`, `ixvm-c`
`1bce568f…`, `verifier` `311d7b0e…`, `aggregation` `7fc6c71d…`, `aggregation-c`
`8f032fcc…`), the Endpoint 1 rows describe the retired Plonkish `IXSTARK6` v2 route, and
`crates/proof-compression/` remains in the tree only for legacy KZG/PLONK compression under `ix legacy`. The tables below have not been re-measured
on the 0.5 pins; in particular the default IxVM-C artifact (315 circuits) has no row.
Regenerate a statistics fixture with
`cargo run --release -p aiur --features stark --example artifact_statistics -- <artifact>.ixa 23`
(`Scripts/CheckFormal.lean` compares the fixture's `artifact_blake3` with the key file).
The earlier measurements:
- **IxVM leaf (`2^23`)** used artifact `5d099cad…` with 247 circuits, trees `[30, 13517, 5334, 1824]` and 39,586 evals as an upper bound with all circuits active. [Historical statistics fixture at 1818e0e7dd](https://github.com/argumentcomputer/ix/blob/1818e0e7ddde11369a281c60e040f6d5436dd276/Tests/Fixtures/fri-security/ixvm-2p23.json)
- **Aggregation (`2^22`):** `stark-export --aggregate` (`7234e606…`, VK `e28ef326…`, 60 circuits, trees `[30, 4407, 1638, 426]`, 12,576 evals, 4.88B lookup rows).
- **Recursion (`2^22`):** `stark-export` (`808269dc…`, VK `874eb75d…`, 53 circuits, trees `[30, 3865, 1422, 360]`, 10,994 evals).
- **Endpoint 1 (`IXSTARK6` v2 Plonkish):** `ep1_statistics` on `7234e606…` + `root-layout.ixl` (`baf7e4f0…`) lowers deterministically in **4 hops**:
  - Hop 1 (`2^24`, 16 circuits, `lb=2, q=128, qpow=20`), Hop 2 (`2^25`, 1 circuit, `lb=2, q=128, qpow=20`), Hop 3 (`2^24`, 1 circuit, `lb=4, q=58, qpow=28, mla=1, lfp=0`), and
  - **Hop 4 (final EP1 1-circuit outer STARK, `2^23`):** `v6` has `pre=79, main=50, s2=24, q=24` (`330` evals, `43` constraints, `60` lookups, `max_deg=9`); `v6-zk` (`2×` blinding → committed degree `2^24`) has `pre=79+2, main=50+2, s2=27+2, q=52+2` (`364` evals, `46` constraints, `60` lookups, `max_deg=8`, `W_R=4`, 16B leaf salts). *(Earlier `soundcalc-ix` measurements at `2^20`, `322/334 KiB` came from a synthetic `3332d5e` audit fixture, not the pinned 0.6 production root.)*

| Production Layer (pinned shape) | Profile `(lb, q, cpow, qpow)` | `soundcalc` UDR | `soundcalc` JBR default / tuned gap | `fri-security` Tensor BCHKS25 | `CertiFRI 64a17ec8` proven Johnson | Non-Interactive ROM (`c=3/2`) 32B BLAKE3 / 64B BLAKE2b-512 | Proof size exp / worst @256b | Proof size exp / worst @512b |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **IxVM leaf (`2^23`)** | **`(2, 128, 0, 20)` *(prod)*** | 106 (106.8) | 132 / **141.3** | **141.03** *(powers: 135.26)* | **135.0** *(pkg: 128.4)* | **127.71** / 141.03 *(pkg: 127.32 / 128)* | 22.1 / 22.1 MiB | 22.9 / 23.0 MiB |
| IxVM leaf (`2^23`) | `(2, 128, 0, 28)` *(pow=28)* | 114 (114.8) | 132 / **144.7** | **144.76** | **137.6** | **127.71** / 144.76 | 22.1 / 22.1 MiB | 22.9 / 23.0 MiB |
| IxVM leaf (`2^23`) | `(2, 160, 0, 20)` *(UD-128)* | **128** (128.5) | 132 / **149.7** | **146.76** | **141.4** | **127.71** / 146.76 *(UD: 127.32 / 128.5)* | 27.3 / 27.4 MiB | 28.3 / 28.4 MiB |
| IxVM leaf (`2^23`) | `(2, 158, 0, 28)` *(UD-135)* | **135** (135.1) | 132 / **149.9** | **147.12** | **142.7** | **127.71** / 147.12 *(UD: 127.70 / 135.1)* | 27.0 / 27.1 MiB | 27.9 / 28.1 MiB |
| IxVM leaf (`2^23`) | `(2, 152, 0, 32)` *(UD-135)* | **135** (135.1) | 132 / **149.7** | **147.12** | **142.7** | **127.71** / 147.12 *(UD: 127.70 / 135.1)* | 26.0 / 26.1 MiB | 26.9 / 27.1 MiB |
| **Aggregation (`2^22`, v6)** | **`(2, 128, 0, 20)` *(prod)*** | 106 (106.8) | 133 / **141.9** | **141.57** *(powers: 136.80)* | **135.6** *(pkg: 128.4)* | **127.71** / 141.57 *(pkg: 127.32 / 128)* | 7.50 / 7.57 MiB | 8.21 / 8.34 MiB |
| Aggregation (`2^22`, v6) | `(2, 128, 0, 28)` *(pow=28)* | 114 (114.8) | 133 / **145.5** | **145.10** | **138.4** | **127.71** / 145.10 | 7.50 / 7.57 MiB | 8.21 / 8.34 MiB |
| Aggregation (`2^22`, v6) | `(2, 158, 0, 28)` *(UD-135)* | **135** (135.1) | 133 / **150.9** | **149.64** | **143.8** | **127.71** / 149.64 *(UD: 127.70 / 135.1)* | 9.16 / 9.24 MiB | 10.0 / 10.2 MiB |
| **Recursion (`2^22`, v6)** | **`(2, 128, 0, 20)` *(prod)*** | 106 (106.8) | 133 / **141.9** | **141.64** | **135.7** | **127.71** / 141.64 | 6.66 / 6.73 MiB | 7.37 / 7.50 MiB |
| EP1 Hops 1–3 (`2^24`/`2^25`/`2^24`) | `(2,128,0,20)` / `(4,58,0,28)` | 106 / 106 / 80 | 131 / 131 / 126 → **141.0 / 140.6 / 139.2** | **141.03 / 140.49 / 139.02** | **134.7 / 134.3 / 134.1** | **127.71** / 139.02 | 1775 / 1351 / 702 KiB | 2659 / 2321 / 1232 KiB |
| **EP1 `v6` (`2^23`, prod)** | **`(4, 58, 0, 28)` *(balanced)*** | 80 (80.9) | 127 / **139.5** | **139.48** *(powers: 137.59)* | **134.6** *(pkg: 128.4)* | **127.71** / 139.48 *(pkg: 127.32 / 128)* | **397.6 / 411.3 KiB** | 647.0 / 674.2 KiB |
| **EP1 `v6` (`2^23`, prod)** | **`(4, 55, 0, 30)` *(compact)*** | 80 (80.2) | 127 / **137.1** | **137.01** *(powers: 135.71)* | **133.1** *(pkg: 128.4)* | **127.71** / 137.01 *(pkg: 127.32 / 128)* | **379.0 / 391.7 KiB** | 616.6 / 642.0 KiB |
| EP1 `v6` (`2^23`, prod) | `(4, 118, 0, 28)` *(UD-135)* | **135** (135.7) | 127 / **147.4** | **147.23** | **144.8** | **127.71** / 147.23 *(UD: 127.70 / 135.7)* | 760.4 / 788.4 KiB | 1233.2 / 1289.3 KiB |
| **EP1 `v6-zk` (`2×2^23`, prod)** | **`(4, 58, 0, 28)` *(balanced)*** | 80 (80.9) | 126 / **139.2** | **139.02** *(powers: 137.30)* | **134.1** *(pkg: 128.4)* | **127.71** / 139.02 *(pkg: 127.32 / 128)* | **444.7 / 459.9 KiB** | 719.1 / 749.3 KiB |
| **EP1 `v6-zk` (`2×2^23`, prod)** | **`(4, 55, 0, 30)` *(compact)*** | 80 (80.2) | 126 / **136.7** | **136.76** *(powers: 135.19)* | **132.4** *(pkg: 128.4)* | **127.71** / 136.76 *(pkg: 127.32 / 128)* | **423.8 / 437.9 KiB** | 685.3 / 713.4 KiB |
| EP1 `v6-zk` (`2×2^23`, prod) | `(4, 118, 0, 28)` *(UD-135)* | **135** (135.7) | 126 / **146.4** | **146.23** | **143.8** | **127.71** / 146.23 *(UD: 127.70 / 135.7)* | 851.5 / 882.7 KiB | 1371.5 / 1433.7 KiB |

*(Notes: "pkg" refers to `CertiFRI` `64a17ec8`'s packaged `(3/4)/2^128` (`128.42 b`) theorem budget, which yields `127.32 b` combined ROM at 32B BLAKE3 and literal `≥ 128.00 b` at 64B BLAKE2b-512; any layer with $\varepsilon_{\max} \le 2^{-135}$ reaches `127.70–127.71 b` at 32B BLAKE3. Under `soundcalc`'s default unpinned gap $\eta = \sqrt{\rho}/100$, EP1 at `2^23` (`2^27` LDE) sits at 127.99 floored to 127 (`v6`) and 126.99 floored to 126 (`v6-zk`); pinning `gap_to_radius` as ZisK and Venus do places every production layer and hop at **136.7–141.9 b** JBR. `soundcalc` over-counts 8-ary FRI leaves by ~5–6 KiB relative to Ix's `compact-v1` codec, which omits the queried leaf itself.)*

#### Evaluation Against the Ethereum Foundation End-of-2026 Target ($\ge 128\text{ b}$ JBR, $\le 300\text{ KiB}$)

Peers on `soundcalc` (`reports/summary.md`, `aa65454`) reach 128 b JBR at
240–292 KiB by pinning `gap_to_radius` and shrinking their final trace to
$2^{15}\text{–}2^{18}$ rows (ZisK 1.4.0-α: 240/247 KiB, 44 UDR → 128 JBR;
Venus 0.1.6: 268/274 KiB, 71 UDR → 128 JBR; Pico 3.1.1: 292 KiB, 128 mixed).
Evaluating candidate Endpoint 1 profiles at Ix's real production circuit widths
(`[79, 50, 24, 24]` for `v6`; `[81, 52, 29, 54]` for `v6-zk`, 256-bit BLAKE3):

| Candidate EP1 Profile | Trace height | `soundcalc` UDR | `soundcalc` JBR def / tuned | Non-Interactive ROM (32B) | Expected / Worst KiB | Meets EF $\le 300$ KiB & $\ge 128$b JBR? | Tradeoff / Requirement |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| Shipped `v6` `(4, 58, 0, 28)`, 8-ary | $2^{23}$ *(prod)* | **80.9** | 127 / **139.5** | **127.71** | 397.6 / 411.3 | No (+98 KiB) | Shipped default; preserves 80b UD floor |
| Shipped `v6` `(4, 55, 0, 30)`, 8-ary | $2^{23}$ *(prod)* | **80.2** | 127 / **137.1** | **127.71** | 379.0 / 391.7 | No (+79 KiB) | Shipped `--compact`; preserves 80b UD floor |
| Tuned `v6` `(4, 49, 0, 32)`, 8-ary | $2^{23}$ *(prod)* | 76.7 | 127 / **129.2** | 127.45 | 341.5 / 352.4 | No (+42 KiB) | Tightest `lb=4` at $2^{23}$ still > 300 KiB |
| **Cand. `v6` `(5, 39, 0, 32)`, 8-ary (`lfp=8`)** | $2^{23}$ *(prod)* | 69.3 | 125.5 / **128.6** | 127.32 | **289.3 / 298.0** | **Yes** *(both exp & worst)* | Needs `lb=5` (`2^28` LDE, 2× final-hop RAM/time); UDR 69.3 < 80 (still > ZisK's 44) |
| **Cand. `v6` `(5, 39, 0, 32)`, 16-ary (`mla=4`)** | $2^{23}$ *(prod)* | 69.3 | 125.5 / **128.6** | 127.32 | **284.6 / 292.3** | **Yes** *(both exp & worst)* | Needs `lb=5` + 16-ary FRI (`mla=4`) |
| Cand. `v6-zk` `(5, 39, 0, 32)`, 16-ary (`lfp=9`) | $2\cdot 2^{23}$ *(prod)* | 69.3 | 124.5 / **128.5** | 127.30 | 313.0 / 320.8 | No (+13 KiB) | `v6-zk` stays above 300 KiB at $2^{23}$ |
| **Multi-arity Hop 3 / 5th hop: `v6` `(4, 49, 0, 32)`, 8-ary** | $2^{20}$ *(shrunk)* | 76.7 | **129.3 / 129.4** | 127.49 | **287.1 / 296.8** | **Yes** *(at `lb=4`!)* | Keeps `lb=4`, 8-ary FRI; UDR 76.7 |
| **Multi-arity Hop 3 / 5th hop: `v6` `(5, 45, 0, 30)`, 8-ary** | $2^{20}$ *(shrunk)* | 73.0 | **128.5 / 139.3** | **127.71** | **277.4 / 286.3** | **Yes** *(+11b JBR margin!)* | Full `127.71b` ROM32; needs `lb=5` |
| **Multi-arity Hop 3 / 5th hop: `v6` `(4, 53, 0, 32)`, 16-ary** | $2^{19}$ *(shrunk)* | **80.4** | **132.0 / 136.5** | **127.70** | **289.0 / 298.3** | **Yes (zero floor loss!)** | Preserves `lb=4`, `UDR ≥ 80`, `JBR_def ≥ 132`, `ROM32 = 127.70b`, `qpow ≤ 32` |

**Takeaway:** At the current `2^23` production Hop-4 height (caused by Hop 3 using
binary FRI `mla = 1, lfp = 0`, which forces 24 rounds of in-circuit BLAKE3 Merkle
verification into Hop 4), `lb = 4` cannot clear 300 KiB (`≥ 341.5 KiB`), whereas
extending Endpoint 1 to `lb = 5` (`(5, 39, 0, 32)`) reaches **284.6–289.3 KiB**
at `128.6 b` tuned JBR (with UDR `69.3 b`, above ZisK's `44 b`). Eliminating
Hop 3's binary-FRI bottleneck (shrinking the final trace from $2^{23}$ to
$2^{19}\text{–}2^{20}$) brings **both** expected and worst-case proof sizes under
**300 KiB at `lb = 4`** without compromising soundness—down to **289.0 / 298.3 KiB**
at $2^{19}$ while retaining `UDR = 80.4 b`, `JBR = 136.5 b`, and `ROM32 = 127.70 b`.

---

#### Multi-hop tiling chain shapes (not covered by the tables in this document)

The pinned `lean-tiling2-v1` ladder has four hops (`tools/ep1-tiling2/manifest.json`,
`"hops": 4`). By the header of `Scripts/BuildEp1Tiling2Bundle.sh`, hop 1 is the wide
`CompressWrap` at the `compact` profile, hops 2 and 3 are `FixedHop` circuits at `W=12`
(6 and 5 narrow shards of at most `2^24` rows; hop 3 has 14 circuits), and the outer hop 4
is a 4-circuit layout at `W=20` with one narrow shard of at most `2^24` rows and one wide
unit. No `fri-security` output exists for those hop artifacts. The two tables below were
estimated for an earlier three-hop chain and are not figures for the pinned ladder; they
are kept because the conclusions under "What holds for them" depend only on the heights,
and the pinned outer hop is also above the `2^19` cap of the `compact` 64.0 b statement.

The earlier three-hop compression chain ended in proofs
whose shapes differ from the `2^23`, one-circuit outer proof that the tables above and the
concrete-shape theorems below describe:

| Proof | Key | Circuits | Largest trace | LDE |
| --- | --- | --- | --- | --- |
| Hop 2 (`compact`) | pinned | 15 (12 narrow shards sharing one fixed table, 1 wide, 2 compact tables) | `2^24` | `2^28` |
| Final (`compact`) | unpinned, one shard | 4 (1 narrow shard, 1 wide, 2 compact tables) | `2^25` | `2^29` |

What holds for them:

- Height caps: `v6_max_log_degree` at `log_blowup = 4` is 27 unpinned and 28 pinned, and the
  backend applies the unpinned cap to both; `tensorCapOk` (`logMaxHeight <= 32`) holds.
- The generic full-cap theorems apply. The concrete-shape results do not: the five
  kernel-discharged shapes are all the `2^23` one-circuit outer proof, and the 64.0 b
  (quantum oracle queries) standard-QRO figure needs `maxLogDegree <= 19`, so only the
  ~61.5 b full-cap post-quantum figure applies.
- The binding classical term is unchanged: 127.71 b of hashing work, from the 32-byte digest.

Estimated interactive terms, from a hand port of the `Ix/Aiur/FriSecurity.lean` formulas that
reproduces the `2^23` rows above, with estimated column, constraint and lookup counts for the
new shapes (not `fri-security` output on the real artifacts):

| Shape | BCHKS25 | CertiFRI proven Johnson | `soundcalc` default gap |
| --- | --- | --- | --- |
| Outer `2^23`, `compact` (reference) | 137.01 | 133.05 | 127.97 |
| Final `2^25`, `compact` | 136.5 | 131.8 | 126.0 |
| Hop 2, `2^24` pinned, `compact` | 136.5 | 132.3 | 126.5 |

The batching and commit terms lose one bit per doubling of the LDE; the proximity-parameter
optimisation absorbs most of it. The `soundcalc` default-gap column falls below the 127 b it
reports for the `2^23` shape.

## Historical Concrete Security Analysis Across Endpoints (Ix 0.5.0 `v6` vs. Legacy Pairings)

> **Ix 0.6.0 Update:** In Ix 0.6.0 ("Bourbaki"), Protocol `v6` (`IXSTARK6\0` v3, `lean-tiling2-v1`, `Fp^3` + BLAKE3) is **retired fail-closed** and superseded by **Pure Protocol `v7`** ($\mathbb{F}_{p^5}$ + `BLAKE2b-512` 128-bit PQ QROM, `lb=3, mla=4, lfp=8, q=187, qpow=28`) + **bound Option D2 `CertiWHIR` `v2`** (`F9 04` `< 512,000 B` / `< 500 KiB` Trans & `F9 05` `< 560,000 B` / `< 550 KiB` `m=23` ZK) (see [Active Pure Protocol `v7` Defaults](#active-pure-protocol-v7-defaults-inner_arity16_default) and [Active Pure Protocol `v7` / `v7-zk` & `CertiWHIR` Details](#active-pure-protocol-v7--v7-zk--certiwhir-zk-128-bit-pq-qrom-q1-details)). Endpoint 3 (BN254) was removed in Ix 0.6.0, and Endpoint 2 (BLS12-381) remains quarantined strictly under `ix legacy`. The table below preserves the historical Ix 0.5.0 `v6` derivation for audit cross-reference.

In historical Release `0.5.0`, the compact output was Protocol `v6` (`IXSTARK6` v3, verified live
in Lean by `OuterCompact.outerAcceptsStrict`), covering one
`compiled-trace-v1` hop and a 4-hop `lean-tiling2-v1` ladder.
The legacy hand-written recursive KZG (`IXCMP…`/`IXBN…`), Plonkish v2
(`IXSTARK6` v2), and **Endpoint 3 (BN254, `IXL3BN1`)** endpoints were removed /
retired and are unconditionally refused fail-closed. The pairing-based Aiur
compression endpoint for **Endpoint 2 (BLS12-381)** remains quarantined solely
as a legacy academic demonstration under `ix legacy` (refused by production
`ix verify`, with no bundled release L3 verifying key or stage manifest; see
[legacy-pairing.md](legacy-pairing.md)).

| Security Dimension | Historical 0.5.0 Endpoint 1: Protocol `v6` / `v6-zk` (**RETIRED in Ix 0.6.0**; replaced by Pure `v7` + `CertiWHIR` ZK) | Endpoint 2: BLS12-381 KZG / EIP-2537 PLONK (`ix legacy --bls12-381`; legacy demo only) | Endpoint 3: BN254 (**REMOVED in Ix 0.6.0**; historical comparison only) |
| --- | --- | --- | --- |
| **Headline Classical Security** | **124 b byte-ROM** (bits of hashing work) single-proof (`OuterCompact.outerAcceptsStrict`, `outerVerify_sound`) / **123 b** two-run (`123.7b`/`123b` for `--stark-zk` via `outerVerify_zk_sound_*`). Each bounds one verifier call. The multi-hop capstones (`CompiledIxVMOuterE2E`, `ConstructiveMultiHopAllShapesE2E`, `FrontendMultiHopE2E`, `CompressWrapMultiHopE2E`) assume `ChildKnowledgeAfter` and a chain of linked hops and have no instance at the pinned keys ([security.md](security.md), section 3); **127.71 b ideal-sponge hash ceiling** (`136.7–141.9 b` interactive JBR / Johnson query-phase estimate, distinct from overall hashing-work soundness; hash-limited by 32B `BLAKE3-256` `c=3/2` collisions — never `128.0b` classical with 32B digests). `CertiFRI` (`64a17ec8`) + `Ix.Cert.Security.SecurityAudit` (121-root manifest) prove full-cap Johnson-regime multi-shard **field-balance** (`BatchStatementHoldsFieldPlain`, $\varepsilon_{\text{rbr}} \le \tfrac{3}{4}\cdot 2^{-128}$, $\theta = 569/1024, L = 5$ inner; $\theta = 37/128, L = 10$ default `ULTRA_COMPACT_400KB_ZK`; $\theta = 77/256, L = 8$ `--balanced` `COMPACT_400KB_BALANCED`), plus a guarded inner field and integer memo reduction at 133 bits per round for fixed-trace keys passing all shape, shard, row and degree gates (`guardedMemo_soundness_133`), and keyed byte-level soundness for `Profile.verifyBytesPinned` (executed directly by pure-Lean `ix verify --ixvm-vk/--aggr-vk` and `verify-multistark`). The integer side conditions of five concrete shapes (`ixvm-2p23` 64sh/4096sh, `aggr-2p22`, `rec-2p22`, `ep1-v6-hop4`) are discharged in the Lean kernel. `Scripts/CheckFormal.lean` compares the `ixvm-2p23` and `ixvm-c-2p23` ceilings with fixtures of the pinned keys (`Tests/Fixtures/fri-security/`). `ep1-v6-hop4` is the outer shape of the removed Plonkish shrinker, not of the shipped one. | **~113.44 b** *(Cheon $q$-SDH on Filecoin $2^{28}-2$ SRS; curve target-group exTNFS ~117–126 b, Pollard-$\rho$ ~127.25 b)* | **~100–103 b** *(BN254 target-group exTNFS; Botrel 2026: $2^{103.2}$ — rejected by 128-bit profile)* |
| **Headline Post-Quantum Security** | **61.5 b per verifier call at the full cap**; **64.0 b** under tighter caps (`≤ 2^23`) that only `ix verify --qrom64` enforces, for a direct IxVM-C batch; about 60.0 b and 62.5 b for an explicit chain of eight hops in which every proof is output (a model chain: the shipped ladders have one and four hops, and a compact proof contains only the last proof). Ideal-sponge standard-QRO in **quantum oracle queries** (zero custom axioms, Zhandry compressed oracle + standard-QRO equivalence in `CertiFRI` `64a17ec8` + `Ix.Cert.Security.SecurityAudit` + `CompiledIxVMOuterQrom` + `CompiledIxVMFullQrom`). **Single-outer narrow recursion assumes local `ChildKnowledge`**. Covers inner binary `v6` (`Pinned.keyOk`), transparent EP1 (`compact400KBBalanced`/Fast/Compact + pinned-VK `outerCompact_outerKeyCheckPinnedVk_stdQro*`), **1-shard hiding outer compact `v6-zk`** (`~61.5b` full-cap via `outerCompactZk_outerZkKeyCheck{,PinnedVk}_stdQro*` & `64.0b` for `≤ 2^21/23/18` via `stdQro64_verifySingleMultiZk_*`), and multi-circuit / 4-circuit `Frontend+IxVM+Aggr+EP1` / zero-loss `ShardedTopo` / explicit-chain 8-hop transparent QRO. 32B `BLAKE3-256` gives `~84–85b` BHT (`83.0b` CMS19) hash headroom (`+19b` above 64b); multi-block byte-level BLAKE3 QROM and multi-circuit hiding QRO are post-0.5. *(A 128-bit PQ `v7` architecture with `Goldilocks^5` + `BLAKE2b-512` is documented below for post-0.5.)* | **0 bits** *(Shor breaks ECDLP / pairings in poly-time)* | **0 bits** *(Shor breaks ECDLP / pairings in poly-time)* |
| **Algebraic / Field Modulus** | Goldilocks $\mathbb{F}_{p^3}$, $p^3 > 2^{191}$ ($\log_2 p^3 = 192.00$b) | $q$: 381b ($\log_2 q = 380.70$, $q^{12} \approx 2^{4568.4}$); $r$: 255b ($\log_2 r = 254.86$) | $q$: 254b ($\log_2 q = 253.60$, $q^{12} \approx 2^{3043.2}$); $r$: 254b ($\log_2 r = 253.60$) |
| **Curve DLP (Pollard-$\rho$ in $G_1$)** | N/A (no elliptic curve) | **~127.25 bits** ($\frac{1}{2}\log_2(\pi r / 4)$) | **~126.62 bits** ($\frac{1}{2}\log_2(\pi r / 4)$) |
| **Pairing Target DLP (exTNFS in $\mathbb{F}_{q^{12}}^*$)** | N/A (no pairing) | **~117–126 bits** *(Barbulescu–Duquesne 2019 / Guillevic 2020 / Botrel 2026)* | **~100–103 bits** *(Kim–Barbulescu 2016 / Guillevic 2020 / Botrel 2026: $2^{103.2}$)* |
| **SRS $q$-SDH (Cheon's attack)** | N/A (transparent, zero SRS) | **~113.44 bits** for public $d = 2^{28}-2$ (exact maximal $D = 2^6 \cdot 3 \cdot 11 \cdot 125527 = 265{,}113{,}024 \approx 2^{27.982} \mid r-1$) | **~113.5 bits** for the 100.8 M published Ignition powers (largest divisor found $d = 3 \cdot 2^{25} = 100{,}663{,}296 \approx 2^{26.585} \mid r-1$; dominated by ~100b exTNFS) |
| **Schwartz–Zippel / Polynomial IOP Loss** | ALI/DEEP/LogUp over $\mathbb{F}_{p^3}$: $\ge 157\text{–}176$b; FRI query: $133.5\text{–}172.8$b Johnson | Over $\mathbb{F}_r$: $\ge 227.9$b at $N=2^{27}$, $\ge 229.9$b at $2^{25}$; folded pairing $254.86$b | Over $\mathbb{F}_r$: $\ge 225.6$b at $N=2^{28}$, $\ge 228.6$b at $2^{25}$; folded pairing $253.60$b |
| **Fiat–Shamir / Merkle Hash Collision** | **Classical prod (`BLAKE3-256`, 32B):** `127.7b` classical BCS / `85.3b` BHT PQ; **64B profile, not shipped (RFC 7693 `BLAKE2b-512`, 512b state):** `255.7b` classical BCS / `170.7b` BHT / `204.8b` CNS / `256b` Grover | Recursive KZG: BLAKE3 (**128b** classical); final PLONK: SHA-256 (**128b** classical) | Recursive KZG: BLAKE3 (**128b** classical); final PLONK: SHA-256 (**128b** classical); Groth16: non-interactive (AGM/KEA) |
| **Subgroup Check Requirement** | N/A | **Mandatory `G1` prime-order check** ($h_1 \approx 2^{125.84} > 1$, $3 \mid h_1$; $\psi(P) = [-u^2]P$) | $h_1 = 1$ in $G_1$ (curve check suffices); $G_2$ has $h_2 = 2q - r$ (checked on SRS import/verify) |
| **Trusted Setup / SRS** | **None (transparent)** | **Filecoin Phase 1 `challenge_19`** ($2^{27}$ trace / $2^{28}-2$ public degree, universal 1-of-$N$, no Phase 2) | **PLONK/KZG:** Aztec Ignition (100.8 M points, exponents $0..100{,}799{,}999$; $2^{28}$ is the 2-adicity of $r$, not the ceremony size; universal 1-of-$N$, 176 participants). **Groth16:** circuit-specific Phase 2 (dev-only / retired) |
| **Zero-Knowledge Posture** | `v6`: transparent non-ZK; `v6-zk`: hiding PCS by design (32B salt, $2\times$ odd-coset, $W_R \ge 4$, 1-circuit); `CertiFRI` (`64a17ec8`) proves an honest-verifier ZK theorem in the ROM for the Lean-model prover with fixed challenges (`v6-zk`) (including the `max_log_arity` minimum-degree floor fix) with distinguishing bound $N_{\text{RO}} \cdot L_{\text{unopened}} / |\text{Salt}|$ ($|\text{Salt}| = 2^{256}$), while the shipped Rust prover derives salts with keyed BLAKE3 from a 32-byte seed and has **no hiding theorem** | Final PLONK: ZK by design (no hiding theorem for the Rust prover); bare recursive KZG: succinct non-ZK | Final PLONK: ZK by design (no hiding theorem for the Rust prover); bare recursive KZG: succinct non-ZK |
| **Target Environment** | **Supported production output** (off-chain / pure-Lean `ix verify`) | Legacy demonstration (`ix legacy`, EIP-2537; refused by production `ix verify`) | **Removed in Ix 0.6.0** (`IXL3BN1` rejected fail-closed everywhere) |

**These rows are per-component figures paired with explicit end-to-end theorems.** The end-to-end statements and their proved and heuristic terms are in [security.md](security.md) and [Ix/Cert/Aggr/Recursion.lean](../Ix/Cert/Aggr/Recursion.lean):
- When the consumer verifies an aggregation root STARK natively (`ix verify`), the root term is CertiFRI's proved bound and the IxVM children rest on `ChildKnowledgeAfter`;
- When the consumer verifies an **Endpoint 1 shrunk STARK (`--stark` / `--stark-zk`)**, `ix verify` runs `OuterCompact.outerAcceptsStrict` live, backed by **124-bit** (`outerVerify_sound`) / **123.7-bit** (`outerVerify_zk_sound_*`) classical byte-ROM theorems (bits of hashing work) on the outer circuit, direct source refinements of all three shipped narrow outer circuits (`StarkShrinkNarrow{,CompressWrap,FixedHop}Refines`), and multi-hop composition theorems (`CompiledIxVMOuterE2E`, `CompiledIxVMOuterExtract`, `ConstructiveMultiHopAllShapesE2E`, `FrontendMultiHopE2E`, `CompressWrapMultiHopE2E`, `ShippedCompressWrapMultiHopE2E`, `CompiledIxVMDlcWitness`, roots of the 466-root `CompiledIxVMClosureManifest`) that assume `ChildKnowledgeAfter` and linked hops and have no instance at the pinned keys, so that for a shipped compact proof the proved statement is the bound on the outer circuit, plus ideal-sponge standard-QRO bounds (`Ix.Cert.Security.SecurityAudit`, `CompiledIxVMOuterQrom`, `CompiledIxVMFullQrom`, `CompiledIxVMShippedOuterQrom`, in quantum oracle queries with explicit witnesses and no unconditional quantum extractor for hidden inner proofs);
- When the consumer verifies only a legacy terminal PLONK proof of Endpoint 2 or 3 (`ix legacy verify`), every STARK is verified inside a circuit, so the only proved terms are the `q`-DLOG reductions of the two SHPLONK stage steps ([EndpointSecurity.lean](../Ix/Cert/AiurCompression/EndpointSecurity.lean)).

### Component-by-Component Security Derivation

#### 1. Endpoint 1 — Native `Fp^3` STARK (`v6` and `v6-zk`)

- **Algebraic IOP errors over $\mathbb{F}_{p^3}$ ($p = 2^{64} - 2^{32} + 1$, $p^3 > 2^{191}$):**
  - Constraint batching (ALI): $\varepsilon_{\text{ALI}} \le C / p^3$ ($\ge 176$b for $C \le 2^{16}$).
  - Out-of-domain evaluation (DEEP): $\varepsilon_{\text{DEEP}} \le (2|D| + \max(d_{\max} N, (q+1)N)) / p^3$ ($\ge 163$b for $N = 2^{24}, \text{lb} = 2$).
  - LogUp lookup argument (`fractionLE_logup_pair_or_zero_denom`): $\varepsilon_{\text{LogUp}} \le (W + 2) L / p^3$ ($\ge 157$b for $L = 2^{29}, W = 64$).
  - FRI batching, commit phase, & DEEP-ALI STARK soundness: Lean proves `CertiFri.P3.Exec.curveListCA_fp3`, `batchedLineListCA_of_curveListCA`, `tensor2DMCA_johnson_of_curveListCA`, and `goldilocksExt3_tensor2DMCA_ud_128` / `goldilocksExt3_zk_tensor2DMCA_ud_128` over $\mathbb{F}_{p^3}$, and connects them to `CertiFRI` (`64a17ec8`)'s executable tensor-batched verifiers—both binary `Stark.verifyBatchTensor` and multi-arity 2/4/8-ary `Stark.verifyBatchTensorMultiArity` at the shipped Endpoint 1 profiles. Across the entire Tier-2 Goldilocks domain (`tensorCapOk`: `kCol + kOpen ≤ 32 ∧ logMaxHeight ≤ 32`), `CertiFRI` eliminates the legacy `2^33`/`2^36` exponential `htensor` cap, proves incremental-sponge `SpongeCommitted` (`c = 3/2`) STARK soundness with collision term $3 N^2 / (2|D|)$ independent of shard count and rounds, and—via mandatory **Stage-1 pinning** (`stage_1_pinning = 1`)—proves full-cap Johnson-regime multi-shard **field-balance** (`BatchStatementHoldsFieldPlain`, $\varepsilon_{\text{rbr}} \le \frac{3}{4} \cdot 2^{-128}$), with a 133-bit round term for the guarded fixed-trace inner verifier (`guardedField_soundness_133`), alongside keyed byte-level soundness for `Profile.verifyBytesPinned` and 1-shard outer compact verifiers (`verifyCompactSingleBytes` / `verifyCompactZkBytes`). **Residual:** Rust `multi-stark` / `stark-shrinker` binaries remain differential/CI-tested rather than extracted from Lean, and the 31 substituted `ixvm-c` functions carry Lean-level kernel-checked backward contracts validated with the native link gate `ShippedLinkGate.ok` (while pure-Lean `ix verify --ixvm-vk / --aggr-vk` and `OuterCompact.outerAcceptsStrict` run CertiFRI's Lean verifiers directly).
- **FRI query-phase soundness (classical & post-quantum QROM):**
  - For rate $\rho = 2^{-\text{lb}}$ and finite-$m$ ($m = 16$) Johnson agreement factor $\theta_J = (1 + \frac{1}{32})\sqrt{\rho} = \frac{33}{32} 2^{-\text{lb}/2}$, each query rejects a far codeword with failure $\le \theta_J$. With $q$ queries and $w$ query PoW bits:
    - Classical query-phase estimate (distinct from overall bits of hashing work): $q \cdot (-\log_2 \theta_J) + w$.
    - Quantum: in the non-interactive protocol a quantum prover's Grover-style search halves the round-by-round exponent (query rule of thumb $(q \cdot (-\log_2 \theta_J) + w) / 2$). In Release `0.5.0`, `CertiFRI` (`64a17ec8`) + `Ix.Cert.Security.SecurityAudit` + `CompiledIxVMOuterQrom` + `CompiledIxVMFullQrom` machine-check per-verifier **~61.5-bit full-cap / 64.0-bit (`≤ 2^23` concrete single-proof)** and **~60.0-bit / ~62.5-bit (8-hop explicit-chain union)** ideal-sponge standard-QRO soundness in **quantum oracle queries** (zero custom axioms; the local quantum extractor and multi-block byte-level BLAKE3 QROM remain open; see [security.md](security.md)).
  - Concrete Endpoint 1 query budgets:
    - Default `v6` `(lb=2, q=128, qpow=20)`: **142.32b** classical (`142.24b` integer floor) / **71.16b** with the exponent halved (quantum) Johnson; **106.79b** UD.
    - Strict UD-128 `(lb=2, q=160, qpow=20)`: **128.49b** classical (`128.48b` integer floor) / **64.25b** halved UD; **172.90b** classical / **86.45b** halved Johnson.
    - Shrinker v1 default `(lb=3, q=78, qpow=20)`: **133.54b** classical (`133.49b` integer floor) / **66.77b** halved Johnson; **84.75b** UD.
    - Shrinker v1 compact `(lb=4, q=66, qpow=20)`: **149.07b** classical (`149.03b` integer floor) / **74.54b** halved Johnson; **80.23b** UD.
    - Shrinker v2 default `(lb=4, q=58, qpow=28)` / `--compact` `(lb=4, q=55, qpow=30)` (`IXSTARK6` Plonkish, `max_log_arity=3`, `log_final_poly_len=8`): **141.39b** / **137.53b** classical Johnson query-phase floor (**70.70b** / **68.76b** halved); **80.90b** / **80.16b** UD. *(None of these profiles reaches 128 bits against a quantum prover under this rule.)*
- **Hash collision & multi-node aggregation ROM bound:**
  - Under straight-line extraction from a single shared random-oracle log (`Ix.Cert.Aggr.MonolithicRom.monolithic_aggrTree_rom_sound`), an adversary making $Q$ oracle queries against an aggregation tree with $M_{\text{verif}}$ verifier queries has forgery probability
    $$\Pr[\text{forge}] \le (Q + M_{\text{verif}})\,\varepsilon_{\max} + \frac{c\,(Q + M_{\text{verif}})^2}{2^{8d}}$$
    with incremental-sponge constant $c = 3/2$ and digest width $d \in \{32, 64\}$ bytes. The theorem takes round-by-round soundness (`MultiRbrSound`) with error $\varepsilon_{\max}$ and the extraction step as hypotheses over abstract types; no theorem discharges them for the shipped verifier, so this is a schema, not a bound on `v6` proofs. The extraction hypothesis `hExtract` identifies the in-circuit hash evaluations of the aggregation circuit with queries to the one oracle; it fails for a circuit computing concrete keyed BLAKE3 (an honest prover's child transcripts are not oracle answers), so the schema is not a bound on the deployed aggregation either. See [Ix/Cert/Aggr/Recursion.lean](../Ix/Cert/Aggr/Recursion.lean) (what recursion can and cannot be proved). Under it the naive $-\log_2 M$ union-bound penalty across $M$-node aggregation trees disappears. (The naive union-bound figure, $+14.24$b covering $M \le 2^{14} = 16{,}384$ nodes at `(2, 128, 0, 20)`, `aggr_johnson_128_union_headroom`, is arithmetic on the query term alone, not a forgery bound: a per-node forgery probability against a $Q$-query adversary is at least $Q$ times that term, plus the other terms.)
  - **Production (`BLAKE3-256`, 32B) vs. the 64-byte profile (`BLAKE2b-512`, not shipped):**
    - **Production 128-bit classical (`DIGEST_BYTES_BLAKE3_256 = 32`):** Live `multi-stark` v6 wire proofs use 32-byte (256-bit) BLAKE3 `derive_key` digests (**127.71b** classical BCS collision resistance, where $3(2^{128})^2 / (2\cdot 2^{256}) = 3/2 > 1$ at the exact $Q = 2^{128}$ boundary, and **85.3b** BHT quantum collision resistance since $(2^{86})^3 / 2^{256} = 4 > 1$).
    - **64-byte profile (`DIGEST_BYTES_BLAKE2B512 = 64`; no prover or verifier uses this digest):** The bounds below are inequalities about the number $2^{512}$; the soundness theorems that use `Digest64` are classical random-oracle statements, so none of this is a post-quantum soundness theorem. The formal 64-byte profile uses **RFC 7693 `BLAKE2b-512`** (`CertiFri.P3.Digest64`, 64 bytes = `8 × UInt64`, true **512-bit internal state**, 128-byte block so 2-to-1 Merkle node compression `left64 || right64` fits in **one single compression block**, with RFC 7693 `personal` domain separation). It achieves **255.71b** classical BCS collision resistance ($\frac{3}{2} N^2 / 2^{512} \le N / (4\cdot 2^{128})$ for all $N \le 2^{128}$), **170.7b** BHT/Zhandry QROM collision resistance ($Q^3 / 2^{512} \le 1 / 2^{128}$ for $Q \le 2^{128}$, $+42.7$b headroom; $Q^3 / 2^{512} \le 1/4$ for $Q \le 2^{170}$), **204.8b** CNS (non-qRAM) collision resistance ($Q^5 / 2^{1024} \le 1/16$ for $Q \le 2^{204}$), and **256b** Grover preimage resistance ($Q^2 / 2^{512} = (Q/2^{256})^2$).
    - **Why `BLAKE3-XOF48` / `BLAKE3-XOF64` are excluded from concrete 128-bit PQ:** Although widening BLAKE3's XOF output to 48 or 64 bytes enlarges the ROM output codomain to $2^{384}$ or $2^{512}$, BLAKE3's internal chaining value (`cv`) is fixed at **256 bits** (`8 × u32`). On every $> 64$-byte input (including every 2-to-1 Merkle node and every multi-block leaf row), an adversary can find internal `cv` collisions in $2^{128}$ classical or $2^{85.3}$ BHT quantum queries, capping concrete collision resistance at `85.3b` PQ regardless of XOF output length. Legacy `DIGEST_BYTES_XOF48 = 48` is constructively rejected by all 128-bit PQ Lean profiles (`negControl_digest48_xof_rejected_128`, `negControl_aggr128_rejects_48b_xof`).

#### 2. Endpoint 2 — BLS12-381 (Filecoin `challenge_19` $2^{27}$ / EIP-2537)

- **Curve parameters:** Barreto–Lynn–Scott family with $k = 12$, seed $u = -\texttt{0xd201000000010000}$:
  - $r = u^4 - u^2 + 1$ (255-bit prime, $\log_2 r \approx 254.86$, 2-adicity $32$),
  - $q = (u - 1)^2 r / 3 + u$ (381-bit prime, $\log_2 q \approx 380.70$, $\log_2 q^{12} \approx 4568.41$),
  - `G1` cofactor $h_1 = (u - 1)^2 / 3 \approx 2^{125.84}$ ($3 \mid h_1$).
- **Discrete logarithm & exTNFS:**
  - Generic Pollard-$\rho$ in $G_1$ / $G_2$: $\frac{1}{2}\log_2(\pi r / 4) \approx \mathbf{127.25}$ bits ($\sqrt{r} \approx 2^{127.43}$).
  - Extended Tower Number Field Sieve (exTNFS) in $\mathbb{F}_{q^{12}}^*$: cryptanalytic literature (Barbulescu–Duquesne 2019, Guillevic 2020, Botrel 2026) places BLS12-381 target-group DLP at **~117–126 bits** classical depending on gate/memory cost model (Botrel 2026 puts it 9.6 bits below Pollard-$\rho$).
  - **Cheon's strong-DLP / $q$-SDH caveat:** Because $r - 1 = 2^{32} \cdot 3 \cdot 11 \cdot 19 \cdot 10177 \cdot 125527 \cdot 859267 \cdot 906349^2 \cdot 2508409 \cdot 2529403 \cdot 52437899 \cdot 254760293^2$ has smooth divisors up to the Filecoin `challenge_19` public maximum degree $d = 2^{28} - 2 = 268{,}435{,}454$, the exact maximal divisor $D \mid (r - 1)$ bounded by $d$ is $D = 2^6 \cdot 3 \cdot 11 \cdot 125527 = 265{,}113{,}024 \approx 2^{27.982}$ (`FILECOIN_CHEON_MAX_DIVISOR` in `kzg/srs/filecoin.rs`). Cheon's algorithm recovers the trapdoor $\tau$ from $[1]_1, [\tau]_1, \dots, [\tau^d]_1$ in $O(\sqrt{r / D} + \sqrt{D})$ group operations: $\frac{1}{2}(\log_2 r - \log_2 D) = \frac{1}{2}(254.857 - 27.982) \approx \mathbf{113.44}$ bits (tighter than the $113.64$b estimate at $D = 3 \cdot 2^{26}$ or $113.93$b at $D = 2^{27}$), at substantial memory/group-operation cost. This is a standard property of all $2^{27}$–$2^{28}$ powers-of-tau ceremonies over 255-bit prime-order subgroups.
  - **Post-quantum:** **0 bits** (Shor's algorithm solves ECDLP and extracts $\tau$ in polynomial time).
- **Mandatory `G1` prime-order subgroup check:** Because $h_1 > 1$, an unvalidated point $P \in E(\mathbb{F}_q)$ can carry non-trivial torsion ($[r]P \neq \mathcal{O}$), breaking KZG binding and deferred pairing accumulation. Ix enforces the fast endomorphism check $\psi(P) = [-u^2]P$ (proved correct for the Lean model by `Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_endoSubgroupCheck_sound` and `IxCCAiur.Compression.KzgPairingSpec.bls12381_g1Validate_prime_order` / `pairingCheckBLS12381L7_sound`) in the hand-written recursive KZG circuit (`recursive/native_curve.rs`), in-circuit in the real 381-bit `7 × 55`-bit `PairingPure` verifier (`entryPairingCheckBLS12381` / `entryTerminalPairingBLS12381`) and Aiur compression backend (`aiur_backend/g1.rs`, `aiur_backend/stages/{gl,narrow,terminal}.rs`), and on EIP-2537 / Rust deserialization. The negative control `negControl_bls12381_missing_subgroup_check_rejected` refutes a Lean profile predicate, not a shipped circuit.
- **KZG / PLONK Schwartz–Zippel & Fiat–Shamir:** Over $\mathbb{F}_r$ ($\log_2 r \approx 254.86$), polynomial identity checks at degree $2^{27}$ (KZG trace cap) and $2^{25}$ (final PLONK) lose at most 27 and 25 bits respectively ($\ge 227.86$b and $\ge 229.86$b); deferred pairing folding loses $\le 1/r$ ($254.86$b); batched Horner openings over $m$ polynomials lose $\le (m - 1)/r$. Fiat–Shamir uses BLAKE3 (recursive KZG) and SHA-256 (final PLONK / `Bls12381PlonkVerifier.sol`), each providing **128 bits** classical collision resistance.
- **SRS provenance:** Filecoin Phase 1 `challenge_19` (`FILECOIN_CHALLENGE_19_BLAKE2B` BLAKE2b-512 pin, verified `FILECOIN_TAU_G1` / `FILECOIN_TAU_G2` anchors, `crates/proof-compression/src/kzg/srs/filecoin.rs`). Universal setup (1-of-$N$ honest participant); no circuit-specific Phase 2 setup.

#### 3. Endpoint 3 — BN254 (**Removed in Ix 0.6.0**; historical rationale)

- **Why BN254 was removed:** Barreto–Naehrig (`alt_bn128`, $q \approx 2^{253.60}$, $r \approx 2^{253.60}$, $q^{12} \approx 2^{3043.16}$) suffers from extended tower number field sieve (exTNFS) attacks in $\mathbb{F}_{q^{12}}^*$ reducing target-field DLP to **~100–103 bits** classical (Kim–Barbulescu 2016, Menezes–Sarkar–Singh 2016, Barbulescu–Duquesne 2019, Guillevic 2020, Botrel 2026) and **0 bits** post-quantum (Shor's algorithm). Endpoint 3 fails Ix's Lean 128-bit compression profile (`negControl_bn254_fq_below_380`, `negControl_bn254_rejected_128`). All BN254 circuits, Solidity verifiers, CLI flags (`--bn254`), and tests were removed in Ix 0.6.0, and the wire tag `IXL3BN1\0` is permanently reserved/retired and rejected fail-closed (see [legacy-pairing.md](legacy-pairing.md)).

---

### Lean-4 Kernel-Certified Properties vs. Cryptanalytic Literature Estimates

All Lean-certified theorems below are checked by Lean's kernel when their
modules build, and `#guard_module_axioms` holds them to strictly standard Lean
axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom
`axiom`, zero `native_decide`/`bv_decide`). CI independently replays every
project module in the full transitive import closure of the kernel, refinement,
and Aiur audit roots with Lean's kernel via `Scripts/KernelReplay.lean` (in
`certified-kernel`, `ixvm-refinement`, and `formal-unit-tests`), in addition to
`leanchecker` on the named audit modules. Definitional closures are SHA-256
pinned in ten manifests, among them `Ix/Cert/Security/ClosureManifest.lean`
(`Tests/Fixtures/release-05-closure-manifest.txt`, 121 roots),
`IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean`
(`Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt`, 466 roots),
`Ix/Cert/Security128ClosureManifest.lean`
(`Tests/Fixtures/security-128-closure-manifest.txt`, 90 roots),
`Ix/Cert/StatementClosureManifest.lean`
(`Tests/Fixtures/statement-closure-manifest.txt`, 652 roots), and
`Ix/Cert/AiurCompressionClosureManifest.lean`
(`Tests/Fixtures/aiur-compression-closure-manifest.txt`, 33 roots). Their constant
counts, digests and regeneration commands are in one table,
[claims.md](claims.md#closure-manifests).

For Release `0.5.0` Protocol `v6` + Stage-1 pinning and Endpoint 1, the pure-Lean CLI
verifier (`ix verify --ixvm-vk / --aggr-vk` via `Ix/Cli/PureStarkVerifierKernel.lean` and
`Ix/Cert/MultiStark/PinnedProductionVerifier.lean`, plus `OuterCompact.outerAcceptsStrict` on
shrunk `IXSTARK6` v3 proofs) and standalone verifier (`Scripts/VerifyMultiStark.lean`) execute
CertiFRI's Lean verifiers (`Profile.verifyBytesPinned`, `verifyCompactSingleBytes`,
`verifyCompactZkBytes`) directly with zero Mathlib, closing the verifier-model gap on the
pure-Lean verification path. The [Route D checker](../IxCC/docs/ep1-bridge.md) requires a grounded
ELF and pinned theorem environment. Rust provers/verifiers
(`multi-stark`, `stark-shrinker`, `ix-proof-compression`), the native `ShippedLinkGate.ok` link gate for the 31 substituted `ixvm-c` functions,
and Solidity verifiers remain differential/CI tested rather than extracted from Lean.

"Lean-Certified" below means that a statement is proved, not that it is about
the compiled binaries that ship. **No machine-checked theorem is about the Rust
or Solidity verifier binaries** (`multi-stark`, `stark-shrinker`,
`ix-proof-compression`, or Solidity): the FRI, STARK, and HVZK theorems are about
`CertiFRI`'s executable Lean verifiers `Fri.verify` (Horner batching),
`Fri.verifyTensor` (binary tensor batching), multi-arity (`2^a` / 8-ary)
tensor-batched FRI (`Fri.verifyTensorMultiArity`), unpruned & pruned-MMCS
`GoldilocksExt3` STARKs, and the `v6-zk` ROM HVZK model (over both 32-byte
`Digest` and 64-byte `Digest64`), the `IxCCAiur` compression and aggregation
proofs cover the certified Lean-compiled AIR/LogUp circuit pipeline
(`Aiur.MultiStarkBridge` → `CompressionIntrinsicsProof` →
`CompressWrapSpec`/`KzgPairingSpec`/`AggregateSpec` → `EndToEndChain` &
`Ix.Kernel.Model`), and the rest are inequalities between numbers or lemmas
about Lean models.

| Category | What Is Established | Authority / Location |
| --- | --- | --- |
| **Lean-Certified** | Goldilocks $\mathbb{F}_{p^3}$ cardinality $p^3 \ge 2^{191}$, irreducibility of $X^3 - X - 1$, exact UD `(5/8)^160 / 2^20 ≤ (3/4)/2^128` & Johnson `(33/64)^q / 2^20 ≤ (3/4)/2^128` ($q \ge 118$), 64B RFC 7693 `BLAKE2b-512` classical BCS (`255.7b`), BHT (`170.7b`), CNS (`204.8b`), & Grover (`256b`) bounds, LogUp `(W+2)L/|K|`, concrete `DynamicRom` instantiations for binary & multi-arity `Fp^3` tensor-STARKs (`soundness_dynamic_rom_starkTensor_fp3_ud`, `soundness_dynamic_rom_starkTensorMulti_fp3_ud`), negative controls rejecting $\mathbb{F}_{p^2}$, `(2,100,0,20)`, `(4,55,0,0)`, 32B digests at $N=2^{128}$ / $Q=2^{86}$, and retired 48B `BLAKE3-XOF48` for concrete 128-bit PQ (BHT/CNS/Grover lines are arithmetic inequalities and consider no quantum adversary) | `Ix/Cert/MultiStark/Audit.lean`, `Ix/Cert/MultiStark/DynamicRom.lean`, `Ix/Cert/MultiStark/Security128Audit.lean` |
| **Lean-Certified** | Pure-Lean RFC 7693 `BLAKE2b-512` spec + 6 kernel-checked KATs, 122 keyed & `derive_key` BLAKE3 KATs, `Blake2b512Domain` `personal` & `Blake3Domain` `derive_key` mode injectivity, `card_digest64 = 2^512`; unconditional `CurveListCA` (`curveListCA_fp3`), **Tier-2 `BatchedLineListCA` (`batchedLineListCA_of_curveListCA`, `tensor2DMCA_johnson_of_curveListCA`) eliminating the `2^33`/`2^36` `htensor` cap across `kCol + kOpen ≤ 32, logMaxHeight ≤ 32`**, and unconditional `Tensor2DMCA`; **incremental-sponge (`c = 3/2`) tensor STARK soundness** and **Stage-1-pinned Johnson-regime multi-shard field-balance** (`ε_rbr ≤ (3/4)/2^128` full-cap) plus the guarded fixed-trace inner 133-bit field and memo reductions (`guardedField_soundness_133`, `guardedMemo_soundness_133`), **1-shard transparent & hiding outer compact classical byte-ROM (`124b` / `123.7b`, bits of hashing work) and concrete ideal-sponge standard-QRO (`~61.5b` full-cap & `64.0b` concrete single-proof, quantum oracle queries)** (`stdQroFull_*`, `stdQro61_5_*`, `stdQro64_*`, `stdQro61_5_verifyCompact{Single,Zk}_*`, `stdQro64_verifySingleMulti{,Zk}_*`), and formal Protocol `v6-zk` HVZK in the ROM for a Lean model of `v6-zk` (`v6Zk_alg_perfect_hvzk`, `v6Zk_hvzk`, `goldilocksExt3_v6Zk_hvzk`, `goldilocksExt3_ultraCompact400KBZk_hvzk` with bound $N_{\text{RO}} \cdot L_{\text{unopened}} / |\text{Salt}|$; no hiding theorem covers the shipped Rust prover) | Upstream `CertiFRI` (`64a17ec8`) & `Ix/Cert/Security/{SecurityAudit,GuardedField,GuardedCounts,GuardedArity,GuardedPerChannel,ClosureManifest}.lean` (**121-root** manifest) |
| **Conditional (not a bound on the deployed system)** | Monolithic single-oracle straight-line ROM extraction across $M$-node aggregation trees on `SpongeInterpFlips` (`c = 3/2`, `sdoomedTensor`), conditional on `MultiRbrSound`, $\varepsilon_{\max}$ and the extraction hypothesis `hExtract`, which fails for a circuit computing concrete keyed BLAKE3; the following are deterministic statements about one execution, not soundness of the pipeline: Shape 17 security envelope equivalence; $M \le 16{,}384$ naive union-bound "headroom" at `(2, 128, 0, 20)`; and full 19-shape pure-Lean aggregation circuit soundness (`AggregatePure` → `AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree`), strict Shape 18 Mode 2/3a validator isolation, and concrete `AggrSemantics` composition (`ixvmShardedAggrSemantics`, `acceptedAggrTree_sharded_yields_kernel_model`, `loweredSystem_compressionCert_aggregate_to_kernel_model`) yielding `Ix.Kernel.Model W` from lowered Multi-STARK AIR/LogUp witnesses | `Ix/Cert/Aggr/MonolithicRom.lean`, `Ix/Cert/Aggr/Security128Audit.lean`, `IxCCAiur/IxCCAiur/Compression/{AggregatePure,AggregateSpec}.lean` |
| **Lean-Certified** | Endpoint 1a (`v6`) & Endpoint 1b (`v6-zk`) shrinker profiles, guardrails, public-input binding, **124b transparent & 123.7b/123b hiding outer compact classical byte-ROM soundness** (`OuterCompact.outerVerify_sound`, `outerVerify_zk_sound_*`, `outerAcceptsStrict`, `outerClaimOkTiling2Checked_spec`, `Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkPreimage_ne_zk`), **direct source refinements of all three shipped narrow outer circuits** (`StarkShrinkNarrow{,CompressWrap,FixedHop}Refines`), **3-stage & 4-stage multi-hop composition theorems across all 4 root shapes** (`CompiledIxVMOuterE2E`, `ConstructiveMultiHopAllShapesE2E`, `FrontendMultiHopE2E`, `CompressWrapMultiHopE2E`, `ShippedCompressWrapMultiHopE2E`, `CompiledIxVMDlcWitness`; under `ChildKnowledgeAfter` and per-hop link hypotheses, with no instance at the pinned 1-hop or 4-hop keys), **ideal-sponge standard-QRO outer & multi-circuit E2E** (`Ix.Cert.Security.SecurityAudit`, `CompiledIxVMOuterQrom`, `CompiledIxVMFullQrom`, explicit witnesses — 61.5b per verifier call, 64.0b under tighter caps, about 60.0b/62.5b for an eight-hop model chain; no unconditional quantum extractor for hidden inner proofs), 11-domain BLAKE3 injectivity, 32B salted Merkle binding, $2\times$ odd-coset witness blinding, half-stride quotient telescoping, $W_R \ge 4$ span failure $< 2^{-126}$ (and $W_R = 3 > 2^{-64}$ negative control), all 4 `v6-zk` guardrails (ROM HVZK proved in CertiFRI `64a17ec8` on the Lean model only; no hiding proof on the Rust prover) | `Ix/Cert/MultiStark/Outer{Compact,Sound,ZkSound,CompiledSound}.lean`, `Ix/Cert/ProgramBridge/OuterTiling2{Key,Sound}.lean`, `Ix/Cert/Compression/StarkShrinker{,Zk,Audit}.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean` (466-root manifest) |
| **Lean-Certified** | BLS12-381 primality of $q, r$, BLS seed identities, $q \ge 2^{380}$, $r \ge 2^{254}$, $h_1 > 1$, 5×80-bit non-native $\mathbb{F}_q$ no-overflow & canonicality, 64-round Straus MSM, mandatory endomorphism `G1` subgroup check (`bls12381_endoSubgroupCheck_sound`) + torsion rejection, KZG batched Horner & folded pairing Schwartz–Zippel bounds (`≤ (m-1)/r`, `≤ 1/r`), `"ix/outer-ir/v1"` encoding injectivity, and constructive rejection of BN254 ($q < 2^{255} < 2^{380}$) & unchecked BLS12-381 cofactor. These are lemmas about Lean models: the `Ix/Cert/Compression` stage theorems quantify over arbitrary circuits and do not mention the shipped Rust circuits or keys | `Ix/Cert/Compression/Security128Audit.lean`, `Ix/Cert/Compression/Bls12381/{Field,CurveMsm,RecursiveKzg,OuterRelation,EndToEnd,Audit}.lean` |
| **Cryptanalytic Literature Estimate (Not Lean-Certified)** | Concrete exTNFS complexity in $\mathbb{F}_{q^{12}}^*$ (BLS12-381 ~117–126b, BN254 ~100–103b), Pollard-$\rho$ & exact Cheon $q$-SDH (`113.44b` on Filecoin BLS12-381) concrete work estimates, and 0b post-quantum security (Shor) for pairing curves | Kim–Barbulescu 2016, Menezes–Sarkar–Singh 2016, Barbulescu–Duquesne 2019, Guillevic 2020, Botrel 2026, Cheon 2006 |
| **External Cryptographic Assumption (Not Lean-Certified)** | Random Oracle / collision-resistance idealization of concrete BLAKE3 and SHA-256; AGM / $q$-SDH / Knowledge-of-Exponent knowledge soundness of KZG, PLONK, and Groth16; 1-of-$N$ honest participant assumption for Filecoin `challenge_19` and Aztec Ignition ceremonies | Standard cryptographic assumptions |
| **Implementation Surface (Differential / CI Tested; no machine-checked theorem)** | Rust provers/verifiers (`multi-stark`, `ix-proof-compression` KZG/PLONK/Groth16, `stark-shrinker`), and Solidity verifiers (`contracts/plonk`, `contracts/groth16`): the code that decides acceptance | Mirror tests (`lean_mirror_matches`), Foundry EVM suites, CPU↔GPU parity tests |

#### Tier-2 `tensorCapOk` Coverage of `CertiFRI` `64a17ec8` Unconditional Johnson Theorems (Elimination of the `2^33`/`2^36` `htensor` Cap)

In earlier `CertiFRI` (`e815d47`), packaged unconditional Johnson theorems required
the exponential product hypothesis `htensor : 2 ^ (kCol + kOpen) * 2 ^ logMaxHeight ≤ 2 ^ ClaimExp`
(`ClaimExp = 36` for `v6` and `33` for `EP1`), which excluded **every** real
production Ix layer—even production `2^23` Endpoint 1 (`2^(10 + 27) = 2^37 > 2^33`).

`CertiFRI` `64a17ec8` discharges `BatchedLineListCA` unconditionally from
`curveListCA_fp3` (`batchedLineListCA_of_curveListCA`, `tensor2DMCA_johnson_of_curveListCA`),
replacing the exponential `2^(kCol + kOpen)` factor in the error term with the
linear factor `kCol + kOpen` and replacing the `htensor` cap with the runtime-checked
Tier-2 domain `tensorCapOk : kCol + kOpen ≤ 32 ∧ logMaxHeight ≤ 32`
(`CertiFri/Stark/Verifier.lean`, `multi-stark` `tensor_shape_within_tier2_cap`).
Every pinned production Ix layer and Endpoint 1 hop lies strictly inside this
unconditionally proved Tier-2 domain, and also clears `GoldilocksExt3JohnsonStark`'s
explicit `hC` / `hZ` system-size bounds ($\le \frac{3}{4} p^3 / 2^{128} \approx 2^{63.58}$)
by more than 34 bits:

| Production Layer (pinned 0.6 artifacts) | `kCol` | `kOpen` | `kCol + kOpen` (≤ 32) | `logMaxHeight` (≤ 32) | Legacy `e815d47` `htensor` (`2^(k+H)`) | `CertiFRI 64a17ec8` Tier-2 `tensorCapOk` |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| IxVM leaf (`2^23`, 247 circuits, `5d099cad…`) | 10 | 11 | **21** | **25** | $2^{46}$ *(exceeded $2^{36}$)* | **Covered** (`21 ≤ 32, 25 ≤ 32`) |
| Aggregation (`2^22`, 60 circuits, `7234e606…`) | 10 | 9 | **19** | **24** | $2^{43}$ *(exceeded $2^{36}$)* | **Covered** (`19 ≤ 32, 24 ≤ 32`) |
| Recursion (`2^22`, 53 circuits, `808269dc…`) | 10 | 8 | **18** | **24** | $2^{42}$ *(exceeded $2^{36}$)* | **Covered** (`18 ≤ 32, 24 ≤ 32`) |
| EP1 Hop 1 (`2^24`, 16 circuits, `lb=2`) | 6 | 7 | **13** | **26** | $2^{39}$ *(exceeded $2^{36}$)* | **Covered** (`13 ≤ 32, 26 ≤ 32`) |
| EP1 Hop 2 (`2^25`, 1 circuit, `lb=2`) | 7 | 3 | **10** | **27** | $2^{37}$ *(exceeded $2^{36}$)* | **Covered** (`10 ≤ 32, 27 ≤ 32`) |
| EP1 Hop 3 (`2^24`, 1 circuit, `lb=4`) | 7 | 3 | **10** | **28** | $2^{38}$ *(exceeded $2^{33}$)* | **Covered** (`10 ≤ 32, 28 ≤ 32`) |
| EP1 Final `v6` (`2^23`, 1 circuit, `lb=4`) | 7 | 3 | **10** | **27** | $2^{37}$ *(exceeded $2^{33}$)* | **Covered** (`10 ≤ 32, 27 ≤ 32`) |
| EP1 Final `v6-zk` (`2×2^23`, 1 circuit, `lb=4`) | 7 | 3 | **10** | **28** | $2^{38}$ *(exceeded $2^{33}$)* | **Covered** (`10 ≤ 32, 28 ≤ 32`) |

*(Historical note: in `CertiFRI` `4f563b7`, LogUp balance was UD-only and `hC`/`hZ` were checked arithmetically; in Release `0.5.0` at `CertiFRI` `64a17ec8` + `Ix.Cert.Security.SecurityAudit`, both are resolved via Stage-1 pinning and Lean kernel-discharged concrete shape ceilings across all 5 production shapes, leaving only `logBlowup ≥ 1` and the runtime `tensorCapOk` guard.)*

---

## Active Pure Protocol `v7` / `v7-zk` & `CertiWHIR` ZK: 128-Bit PQ (QROM-Q1) Details

To achieve concrete **128-bit post-quantum security in unbounded-depth QROM (Model Q1)** across the active Ix 0.6.0 transparent STARK stack (IxVM, 21-shape `0..20` Aggregation, ZKML, and bound Option D2 `CertiWHIR` `v2` Endpoint 1), **Pure Protocol `v7` / `v7-zk`** is the **sole active default protocol** in Ix 0.6.0 (replacing retired `v6` / `Fp^3` / BLAKE3 / `mla=1`):

| Parameter | Active Pure `v7` Inner Default (`INNER_ARITY16_DEFAULT`) | Pure `v7` / `v7-zk` Presets (`Ix/Cert/V7/Params.lean`) | Active Endpoint 1: Bound Option D2 `CertiWHIR` `v2` (`F9 04` / `F9 05`) |
| --- | --- | --- | --- |
| Base field | Goldilocks $\mathbb{F}_p$, $p = 2^{64} - 2^{32} + 1$ | Goldilocks $\mathbb{F}_p$ | Goldilocks $\mathbb{F}_p$ |
| Extension field | $\mathbb{F}_{p^5} = \mathbb{F}_p[X]/(X^5 - 3)$ ($\approx 320$ bits, `extension_degree = 5`) | $\mathbb{F}_{p^5}$ (`extension_degree = 5`; `fp6` byte `6` rejected fail-closed until end-to-end) | $\mathbb{F}_{p^5}$ |
| Hash / Merkle / Transcript | RFC 7693 `BLAKE2b-512` (512-bit state, 64 B `[u64; 8]` digests, 16 B `personal` domain separation) | RFC 7693 `BLAKE2b-512` (`v7-zk` `F9 02`: **`64 B` = `512`-bit keyed `BLAKE2b-512` leaf salts**, `zkLeafSaltBytes = 64`, `fixed_outer_shape = true`) | RFC 7693 `BLAKE2b-512` + ZOOK MSB blinding (`64 B` keyed leaf salts on `F9 05`) |
| Fiat–Shamir mode | Chained-absorb + counter-mode squeeze (`state_r = H_abs(r ‖ state_{r-1} ‖ msg_r)`) | Chained-absorb + counter-mode squeeze | Fiat–Shamir over `BLAKE2b-512` (`CertiWHIR`) |
| Multi-shard LogUp | Mandatory Stage-1 pinning (`stage_1_pinning = true`), `≤ 4,096` shards | Mandatory Stage-1 pinning, `≤ 4,096` shards (`maxBatchShardsFp5 = 4096`) | Bound Hop-3 (`CoreChipAir` v2) + Hop-4 (`WhirVerAir`) `WHIR-in-WHIR` (`m=23` ZK `F9 05` `< 560,000 B` / `~526–530 KiB`; Trans `F9 04` `< 512,000 B` / `~497–498 KiB`); standalone PCS `m=20` (`N=2^20`, `C=20`, `k=3`, `fln=8`, `b0=6`, `m_ext=21`): `482–493 KiB` |
| FRI / WHIR parameters | **`(lb=3, q=187, cpow=0, qpow=28, mla=4, lfp=8, cap=0)`** *(active default)* | Also locked in `Params.lean`: 8-ary `(3, 187, 0, 28, mla=3, lfp=8)`, `ep1Lb4` `(4, 136, 0, 28, mla=3, lfp=8)` (`mla=1` retired fail-closed in prod) | **Bound Option D2 `v2` (`m=23`, `qpow=34` ZK / `qpow=28` Trans):** `F9 04` `497.29–497.97 KiB` (`4.06–4.07 ms` Rust, `1.58–1.96 s` pure-Lean), `F9 05` `526.22–529.65 KiB` (`4.33–4.37 ms` Rust, `1.68–2.06 s` pure-Lean). **Standalone `m=20` PCS:** `CDHZ25` `q=[86,63,50,41], qpow=28` (`491–494 KiB`), `v7-J` `q=[84,61,49,41], qpow=28` (`481–484 KiB`), `~3.5–3.7 ms` Rust |
| Certified RBR / QROM-Q1 | $\varepsilon_{\mathrm{rbr}} \le \frac{3}{4} \cdot 2^{-261}$ ($\theta = 401/1024, L = 10$); `+2`-bit `CDHZ25` union bound for `≤ 4,096` shards; **$\le ((Q + N_v) / 2^{128})^2$** (conditional on `hForge` via Zhandry compressed oracle `C1=16, C2=16` & CMS19 `C1=32, C2=128`) | Same `CDHZ25` `128`-bit QROM-Q1 floor (`ep1Lb4`: $\theta = 287/1024, L = 14$) | `Cryptix/CertiWHIR` (`Cryptix @ 469e747`) + `Proofs/CryptixProofs/CertiWHIR` (`WhirExt5Sound`, `WhirQrom`, `WhirZk`, `40 / |Fp^5| ≤ 2^-314` ZK bad-challenge bound); Hop-3/4 AIR & `EnvelopeV2` wired E2E (`ACCEPT` + `5/5` tamper REJECT on Full-`Mathlib` & pinned `Init`) |

- **Rust & Lean Parameter Mirror:** `crates/stark-key/src/security.rs` (`check_v7_pq_128`), `crates/aiur/src/trace/stark/v7.rs` (`V7Parameters`, `V7Backend`, `V7ZkBackend`), `crates/ix-prover/src/whir.rs` (`CertiWHIR` `F9 05`), mirrored in `Ix/Cert/V7/Params.lean` (`innerLb3Arity16Params`, `zkLeafSaltBytes = 64`) and `Ix/Aiur/Parameters.lean` (`meetsSecurityFloorV7Pq128`, verified by `lean_mirror_matches`).
- **In-Circuit Aiur Primitives:** `Aiur/Aiur/Library/Field/GoldilocksExt5.lean`, `Aiur/Aiur/Library/Blake2b512.lean` (reusing existing `UInt8` tables), `MultiStark/MultiStark/Modules/V7/Primitives.lean`, `MultiStark/MultiStark/Modules/V7/AggregationV7.lean` (`21` shapes `0..20` incl. `k=4` QuadJoin Shapes `19`–`20`), and `MultiStark/MultiStark/V7Program.lean`.
- **Machine-Checked Lean 4 QROM-Q1 Audit (`Ix/Cert/Security/Security128PqAudit.lean`):** Directly pins `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero `bv_decide`, zero custom axioms) across `CryptixProofs.CertiFRI.Qrom.CompressedOracle` (conditional on `hForge`, or an instantiated lifting model), `CryptixProofs.CertiFRI.P3.GoldilocksExt5*`, and concrete discharged shape theorems for `ixvm-2p23` (64 and 4,096 shards), `ixvm-c-2p23`, `aggr-2p22` (16 shards), `rec-2p22` (1 shard), and Endpoint 1 `ep1-v7-hop4`. *(Legacy Endpoint 2 BLS12-381 KZG/pairings remain 0 bits PQ; Endpoint 3 BN254 was removed in Ix 0.6.0.)*

---

## Changing the Parameters

1. Update `Parameters::DEFAULT` (`crates/aiur/src/trace/stark.rs`) and its Lean
   mirror (`Ix/Aiur/Parameters.lean`) together. If any floor constant changes,
   update `crates/stark-key/src/security.rs` and `Ix/Aiur/Parameters.lean`
   together; `lean_mirror_matches` checks parity.
2. Run `lake exe fri-security` on representative proofs under the new parameters
   with `--regime johnson --require-min-bits 127` (for shipped 32-byte BLAKE3,
   hash-limited at 127.71b) or `--digest-bytes 64 --regime johnson --require-min-bits 128`
   (for the 64-byte profile), and verify UD $\ge 80$b, to confirm every regime
   remains above the security floor.
3. Every verifying key changes: the IxVM key, the recursion and aggregation keys
   (`tools/formal-aiur.keys`, updated via `lake env lean --run Scripts/CheckFormalKeys.lean --update`),
   and any compression release keys / stage manifests derived for the root key.
   When a 1-hop `compiled-trace-v1` or 4-hop `lean-tiling2-v1` `shrinker stark` line changes, re-derive the EP1 pins: `lake exe ep1-pinned-keys` / `lake exe ep1-tiling2-pinned-keys --print-pins` print the `Digest` literals for `Ix/Cert/MultiStark/OuterCompiledPinned.lean` / `OuterTiling2CompiledPinned.lean` (plus `Ep1Claim.lean`), then `lake env lean --run Scripts/VerifyEp1Elf.lean --profile <P> --nat-cells --derive-pins` prints the Mode `0x03` Route D pins.
4. Run `lake env lean --run Scripts/CheckFormal.lean` to prove and verify IxVM,
   recursion, and aggregation under the new parameters.

For measurements, `compare` (`crates/stark-verifier/examples/compare.rs`) takes
`--parameters LOG_BLOWUP,QUERIES,COMMIT_POW,QUERY_POW`, and `--below-floor` for
research-only weaker settings.

---

## Historical Reference: Legacy `v5` ($\mathbb{F}_{p^2}$) Parameter Tradeoff Study

For provenance, the table below records the original legacy `v5`
($\mathbb{F}_{p^2}$, 100 queries, 220 conjectured bits) parameter sweep measured
on 2026-11-07 at `b919c570` on a 64-core Xeon 6975P-C (`compare --parameters`,
`Nat.add_comm` IxVM + recursive verifier). Protocol `v6` retired these
$\mathbb{F}_{p^2}$ / 100-query settings because the quadratic extension field
capped Johnson security near ~80 bits and conjectured security at 92.2 bits;
the relative blowup vs. query cost tradeoffs (higher `log_blowup` shrinks proofs
at the expense of LDE memory and prover time, while higher query PoW adds ~6 s
at 28 bits) remain informative when tuning Protocol `v6` profiles such as
`(2, 128, 0, 20)` vs. shrinker `(3, 78, 0, 20)` and `(4, 66, 0, 20)`.

| Legacy `v5` `(lb, q, cpow, qpow)` | Conjectured query | IxVM prove (s) | IxVM proof (MB) | Recursion cells (M) | Recursion FFT cost (G) | Recursion prove (s) | Recursion peak RSS (GB) | Recursion proof (MB) | `v5` $\mathbb{F}_{p^2}$ UD | `v5` $\mathbb{F}_{p^2}$ Johnson (BCHKS25 / DKT26) | `v5` $\mathbb{F}_{p^2}$ Conjectured |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1, 64, 0, 0 *(#678)* | 64 | 0.49 | 6.00 | 930 | 142 | 20.7 | 45.8 | 3.17 | 26.6 | 31.9 / 31.9 | 62.3 |
| 2, 100, 0, 20 *(retired `v5`)* | 220 | 0.69 | 9.20 | 1,037 | 160 | 29.4 | 71.1 | 4.88 | 87.8 | 80.3 / 82.9 | 92.2 |
| 1, 200, 0, 20 | 220 | 0.56 | 17.90 | 1,839 | 292 | 39.9 | 82.9 | 9.36 | 92.2 | 81.0 / 83.8 | 92.2 |
| 3, 67, 0, 20 | 221 | 0.92 | 6.32 | 944 | 144 | 40.1 | 111.7 | 3.39 | 75.6 | 77.8 / 80.9 | 92.2 |
| 4, 50, 0, 20 | 220 | 1.36 | 4.84 | 929 | 141 | | | | 65.6 | 75.3 / 78.9 | 92.2 |
| 2, 96, 0, 28 | 220 | 6.59 | 8.85 | 1,032 | 159 | | | | 91.8 | 80.3 / 82.9 | 92.2 |
| 2, 100, 16, 20 | 220 | 0.75 | 9.20 | 1,037 | 160 | | | | 87.8 | 80.3 / 82.9 | 92.2 |
