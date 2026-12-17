# C1-certifri-theory: CertiFRI formal soundness development (statements, assumptions, parameters, proof integrity)

Trees: CertiFRI `/home/sam/repos/CertiFRI.audit-05` @ `784c2b8`; Ix `/home/sam/repos/ix.audit-694` @ `3772dda3b`.
Static review only. Nothing was built, so I could not confirm that the proofs at `784c2b8` compile. Every
"proved" below means "stated in Lean with no escape hatch in the source, and covered by the CI gates".
Scratch scripts: `/tmp/claude-1000/s/931617689106/scratchpad/audit/c1/` (`closure.pl` computes the import
closure, `params.pl` the Johnson/query arithmetic, `ca.pl` the CA-threshold arithmetic).

## Findings

### C1-1: The 61.5-bit QROM headline ("covers its circuit statement") proves only `BatchHasWitness`, which does not bind the key's fixed traces
- Severity: **Medium**, DOC-MISMATCH (claims vs. theorem; non-default security level, not an acceptance bug)
- Confidence: confirmed
- Locations:
  - Predicate: `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/Qrom/StarkPinnedQrom.lean:3114-3140` (`BatchHasWitness`)
  - CertiFRI theorems: `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/P3/GoldilocksExt3QromFull.lean:153-232` (`stdQroFull_verifyBatchTensorPinned_v6_uncond{,_checked}`), `:233-...` (`stdQro61_5_*`), `:911-1001` (`stdQro64_*_concrete_uncond_checked`)
  - Ix consumer: `/home/sam/repos/ix.audit-694/Ix/Cert/Security/SecurityAudit.lean:373-413` (`innerV6_keyOk_stdQro61_5`)
  - Ix claim: `/home/sam/repos/ix.audit-694/docs/security.md:9-10,18-20,93` ("A single verifier call ... covers its circuit statement"; "61.5 bits per verifier call at the full cap, for a key passing `keyOk`")
- What is wrong: `BatchHasWitness M sys a` says that there exist polynomial tuples `w` for every active (shard, circuit), **and** challenges `z₀ β γ`, such that the constraints hold, the stage-1 projections match the pinned values at that `z₀`, and the lookup items balance in the field. The tuple `w` contains the preprocessed (fixed) columns. Nothing relates them to `sys.preprocessedCommit` or to a fixed trace `T`, and the challenges are existential. The deployed Ix inner keys have fixed traces (`docs/claims.md:315`; the `hfix : noFixedOk key = false` branch of `Ix/Cert/MultiStark/PinnedSoundness.lean:434`). For them the 61.5-bit theorem says only "for some fixed tables, the batch is satisfiable". It does not say "the batch is satisfiable for this program's tables". The variants that bind `T` (`innerV6_keyOk_fixedKeygenBase_stdQro*`, `stdQro61_5_*_keyChecksPinnedImported`) require `balanceKeyOk`. Grouped Aiur keys fail that check (`docs/security.md:39`, `docs/claims.md:163`). So **no QROM theorem binds the fixed traces of a shipped inner key**.
- Scenario: a quantum adversary aims at a false IxVM claim C that would be true if the fixed-column tables (ROM, function tables, range tables) were different. The 61.5-bit theorem bounds only the probability of "accept ∧ no tables at all make the batch satisfiable". It gives no bound for C. The classical byte-ROM path does bind `T` (`soundness_verifyBatchBytes_pinned_keyed_field_tight` concludes `BatchStatementHoldsFieldPlainBase … T`), so the classical 124-bit claim is not affected.
- Refutation attempts: the scope is disclosed in the `SecurityAudit.lean` module docstring ("Unkeyed theorems … prove `BatchHasWitness` … unconstrained existential `pre` columns (arbitrary `preprocessedCommit`, without `FixedTrace` `T`)"), but not in `docs/security.md`, `docs/claims.md` or the release claim. I grepped `docs/` for `BatchHasWitness`/"existential": the only hits are machine-generated binder dumps in `docs/claim-binders.md`. This finding is refuted if the shipped inner keys have no semantically relevant fixed columns, or if a keyed QROM theorem without `balanceKeyOk` exists. I found neither.
- Fix direction: state in `docs/security.md` that the QROM row concludes witness existence with free fixed columns. Alternatively, prove a keyed QROM theorem in the field-balance form (`*_field`, no `balanceKeyOk`), as was done classically.

### C1-2: Statement locks do not cover the theorems Ix cites, and README says they do
- Severity: **Low**, DOC-MISMATCH (gate weaker than documented)
- Confidence: confirmed
- Locations: `/home/sam/repos/CertiFRI.audit-05/scripts/check-locks.sh:9-15` (scans only `Proofs/CertiFriProofs/Audit128/*.lean`); `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/Audit05Qrom64.lean:76-412` (83 `#print axioms` pins, 0 `#check` locks); `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/Audit128.lean` (214 axiom pins, 71 `#check` locks); README `/home/sam/repos/CertiFRI.audit-05/README.md:22,424-425` ("their statements are locked under `Audit128/`", "locked by `#guard_msgs` in `Audit128.lean`").
- What is wrong: 297 constants are axiom-pinned in the two top-level audit files, and 240 of them have no statement lock anywhere. These include every `stdQro*`/`qrom64*` theorem (both Ix-cited `*_concrete_uncond_checked` theorems among them), README's headline `rbrSound_pcsTensor_johnson_v6_569_1024_full`, `rbrSound_pcsTensor_johnson_v6_full` and `soundness_verifyBatchTensorPrunedSpongeJ_v6_569{,_digest64}` (list: `comm -23 toppins alllocks` in the scratch dir). `Audit128/Signatures.lean:43` itself says "An axiom pin passes for any statement". The global `CheckAxioms.lean` already enforces the axiom set, so these pins add nothing. Ix's `SecurityAudit.lean:3239-3270` also pins only axioms for the cited CertiFRI theorems. Separately, no lock `#print`s the semantic definitions the statements are phrased in (`BatchHasWitness`, `BatchStatementHolds*`, `Profile.verifyBytesPinned`, `Admissible.pinningOk`, `batchPinnedPrunedSpongeAccepts`). A locked statement can therefore keep its exact text while its meaning changes.
- Scenario: a future CertiFRI commit weakens a hypothesis or conclusion of `stdQro64_…_checked`, or changes `BatchHasWitness`, in a way that still typechecks in Ix. Neither repo's CI fails, and a reviewer relying on the "locked" claim does not notice. This is not exploitable at the pinned rev.
- Fix direction: run `check-locks.sh` over `Audit128.lean` and `Audit05Qrom64.lean` as well, add `#check @` locks for every theorem Ix cites, and add `#print` locks for the statement predicates and the verifier entry points.

### C1-3: Ix's security table gives the wrong θ/L/regime for the shipped 4-hop `*_LB5` presets
- Severity: **Low**, DOC-MISMATCH
- Confidence: confirmed (arithmetic); the multi-shard part is plausible
- Locations: `/home/sam/repos/ix.audit-694/docs/security.md:44-46` (column "Full-cap CertiFRI RBR (`Pinned.keyOk`, `logMaxHeight ≤ 32`)" gives `θ=37/128, L=10` / `77/256, L=8` / `79/256, L=7` for both the 1-hop and the `(5,44|45|47,…)` 4-hop presets). CertiFRI: `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/P3/UnpinnedMultiLb5.lean:8-20,33-60`, `/home/sam/repos/CertiFRI.audit-05/CertiFriP3/KeyChecks.lean:57-94` (`listBound` 12/13/12; `pinned` excludes all lb5 presets), `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/Exec/MultiArity/SpongeSoundness.lean:2297,2338,2387`.
- What is wrong: for `logBlowup=5`, CertiFRI proves the presets at `θ=27/128, L=13` (ultra) and `θ=109/512, L=12` (balanced, fast), with `Hmax=31`, for **one-shard unpinned** batches only (`hshards1 : P.bounds.shards = 1`). With the θ the doc states, the query term would be about 108.8, 106.0 and 103.7 bits instead of 128 (`params.pl`). The column header (`Pinned.keyOk`, `≤ 32`) does not apply to these presets either. The release commit message mentions a "12-shard Hop 2" in the tiling2 ladder. If any 4-hop hop is a multi-shard batch at an lb5 preset, no CertiFRI theorem covers it, pinned or unpinned.
- Fix direction: give the lb5 rows their own θ/L/Hmax and state that they are one-shard. Have the 4-hop reviewer confirm the shard count of each hop key.

### C1-4: The 128-bit claim depends entirely on a new, linear-in-n Johnson-range correlated-agreement theorem; the margins are thin
- Severity: **Info** (no defect found; flagged because a single formal artifact carries the whole bound)
- Confidence: confirmed (statement and arithmetic); the proof itself could not be checked
- Locations: `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/Theory/ProximityGap/CurveListCA.lean:1-120` (threshold), `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/Theory/ProximityGap/JohnsonMCA.lean:64-75` (`CurveListCA` definition), `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/Exec/SoundnessSponge.lean:2468` (`curveListCA_fp3`), `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/P3/GoldilocksExt3Soundness.lean:459-505`.
- Notes:
  - `CurveListCA` is the natural "peeling" form of list correlated agreement. If more than `T(n,d,A,m)` values β give a combination close to a polynomial not generated by the current list, then a new correlated tuple exists. I found it non-vacuous.
  - The threshold has a Z-degree independent of `n`, so the round error is about `C·d/|F|` (linear in the domain). BCIKS20's published Johnson bound would give roughly `(m+½)^7 n²/(3ρ^{3/2}|F|) ≈ 2^-109` at `n = 2^32`, `θ = 569/1024`, which is **far from 128 bits**. The docstrings cite BCHKS25/DKT26 for the improved analysis.
  - My recomputation of the kernel-checked side conditions at `Hmax = Kmax = 32`, using the theorem's own `curveListRatioBound`:
    - `θ=569/1024`: α (batching) uses 83.45% of the `¾·2^-128` budget; β (folding) uses 5.2%.
    - `θ=71/128`: α uses 99.56% of the budget.
  - `JohnsonMCA.lean:40-45` still says that discharging `CurveListCA` "remains the single remaining algebraic bridge". That contradicts `CurveListCA.lean`.
- Suggestion: have this result independently reviewed before relying on it. Keep the stale docstring from misleading readers.

### C1-5: No CertiFRI theorem covers keys chosen by the adversary (dynamic or external VKs)
- Severity: **Info**, DISCLOSED in CertiFRI (`TODO.md:211-214`)
- Confidence: confirmed
- Every experiment either fixes `sys` before the adversary runs (the QROM state type depends on `sys`; the classical theorems take `sys` and `s₀` as parameters), or generates the key inside the experiment from a fixed `T` ("pre-adversary honest keygen", `VerifyBytesPinnedKeyed.lean:1-30`: the root is computed by oracle queries before adversary query 0, and the adversary receives the key bytes). The statements (claims, messages, proof) are adaptive.
- This matches Ix's pinned constant keys. For `--aggr-mode dynamic`, Shape-17 `--dynamic-vk` and external VKs, no CertiFRI theorem applies. Any Ix soundness claim about child proofs under prover-supplied keys needs its own argument. Boundary for the Ix aggregation reviewer.

### C1-6: Knowledge soundness exists only classically, with a non-constructive extractor; the QROM gives plain soundness only
- Severity: **Info**, DISCLOSED
- Confidence: confirmed
- Classical:
  - Byte-level knowledge theorems exist for the pinned verifier with a generated key (`Exec/Stark/ExtractPinned*.lean`, `P3/VerifyBytesPinnedExtract*.lean`) and for one-shard unpinned batches.
  - The extractor is a classical choice function of the oracle log, and its efficiency is not addressed (`README.md:148-153`, `TODO.md:290-314`).
  - Multi-shard unpinned batches have no extractor.
- QROM: the theorems conclude `¬BatchHasWitness` (plain soundness, with the weakness of C1-1). There is no quantum extractor.
- Consequence: Ix's recursive claims need `ChildKnowledgeAfter` (knowledge after a query prefix, inside a composition), which CertiFRI does not provide. Disclosed in Ix.

### C1-7: The CertiFRI TODO/README "disclosed gaps" list is stale and partly garbled
- Severity: **Info**, DOC-MISMATCH
- Confidence: confirmed
- Items:
  - `TODO.md:315-320` and `docs/hiding-zero-knowledge.md:564-570` call several files "written … not yet compiled" or "unbuilt" (`P3/VerifyBytesUnpinnedExtractMulti`, `Exec/Stark/ExtractOneShardPlain`, `ExtractOneShardBase`, `Audit128/ExtractOneShard128`, `P3/ByteZkObligations`, `P3/PowSearch`, `P3/OracleSplit`, `P3/HonestRunC`, `Exec/Zk/HidingProver*`). All of them are imported from `Proofs/CertiFriProofs.lean`, so CI builds and axiom-checks them.
  - `TODO.md:442-457` lists the byte-level hiding RO theorems as open, yet `P3/VerifyCompactZkBytesPreset.lean` defines `verifyCompactZkBytes_soundness_v6zk_*`.
  - `TODO.md:82-170` contains duplicated and interleaved paragraphs.
  - `README.md:11` still says "The protocol is not zero-knowledge".
- None of this hides a gap, but a reader cannot use TODO.md as an authoritative list of what is open.

### C1-8: The bits accounting: "124 bits" counts weighted hashing work, and query counting gives about 111.5 bits at 2^16 shards
- Severity: **Info**, DISCLOSED (`docs/security.md:5-7`)
- Confidence: confirmed
- `tightBound` (`/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/P3/TightBoundDefs.lean:46-60`) charges collisions at `tightQueries = (NT+(NT+N))(S+10) + W + 9Q`. Here `W` is the adversary's transcript-payload load in 32-byte words, capped at `S+1` per query (`TranscriptSimCost.lean:41`).
- Counting queries (`W = Q(S+1)`), the collision term `3((S+10)M₀)²/2^257` reaches 1 at about `2^(128.4 − log2(S+10))` queries: about 115.7 bits at `S=4096` and 111.6 at `S=2^16`. This matches the disclosure.

### C1-9: Proof-integrity grep classification: no escape hatch reachable from any theorem
- Severity: Info (verified-clean result, kept here because the brief asked for it)
- `sorry` (20 files / 29 hits): all inside docstrings or comments (each is a backticked "zero `sorry`"). `check-options.awk` (a lexer that skips comments and strings) would fail the build on a code occurrence.
- `native_decide` (12 files) and `bv_decide` (8 files): all in comments ("zero `native_decide`"). None in code.
- `axiom` (1 hit): `scripts/CheckAxioms.lean:22`, the deliberate canary `CertiFriAxiomCheck.canary`. That file is not part of any library. The script fails unless it finds the canary's dependency.
- `reduceBool|trustCompiler|skipKernelTC` (1 hit): a comment in `scripts/CheckAxioms.lean:15`.
- Also checked, all absent from code in `CertiFri/`, `CertiFriP3/` and `Proofs/`: `implemented_by`, `@[extern]`, `@[export]`, `unsafe`, `partial def`, `opaque`. The only `partial def` is in `scripts/KeyBalanceChecks.lean:77`, a heuristic script outside the libraries.
- The single `@[csimp]` (`CertiFri/Verifier.lean:269`) is a proved equation.
- The only `set_option` exemption is `maxRecDepth 8192` (`CertiFriP3/Blake2b.lean:609`), which is harmless.

## Answers to the brief's questions (condensed)

**Q1 Headline statements.**
- Inner `v6`:
  - Classical: `verifyBytesPinned_soundness_v6_569_keyed{,_plain}{_field}{_base}{_tight}`. Ix uses the `_keyed_plain_field_base_tight` form through `Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight`.
  - Game: a template key `k₀`. The fixed root is computed from `T` by oracle queries; then the adversary gets the key bytes and makes Q queries. It outputs (claims, messages, proof) bytes adaptively. Then the verifier runs.
  - Oracle: one random function on `DomainSep.KeyedInput` (BLAKE3 `derive_key` context key plus payload bytes) for Merkle leaves, compressions and the transcript chain. The byte transcript is linked to a field-level ideal sponge by a proved simulator (`P3/TranscriptSim*`, `ByteLinkHybrid`). The loss covers digest collisions and rejection sampling: a failed sample makes the verifier reject (`ByteFailClosed`).
  - Conclusion: `BatchStatementHoldsFieldPlainBase … T` (zeros on rows of the fixed and main columns, fixed columns equal to the interpolants of `T`, base-field tuples, lookup balance in the field). This is soundness in the language sense; knowledge versions exist separately (C1-6).
  - Bound: `(5M₀+SQ)/2^128 + 3(M+SQ+NT)²/2^257 + hybridLoss`. The `5M₀` term is the round-by-round error of 2^-128 per squeeze, at most 5 squeezes per byte query. Per round, `ε_rbr ≤ ¾·2^-128` is the maximum over:
    - batching: `K·(cT + 2LJ·(1-θ)2^H)/|F|`;
    - folding: `(2cT + LJ(1-θ)2^H)/|F|/2^cpow`;
    - queries: `θ^q/2^qpow`;
    - constraint challenge α: `L(constraintBound−1)/|F|`;
    - DEEP point ζ: `(L·zetaBound + cosetBound)/|F|`;
    - pinning point z₀: `C(L,2)·rows/|F|`;
    - LogUp β: `2·rowItemBound/|F|`;
    - LogUp γ: `2·rowItemBound·lenBound/|F|`.
  - The non-FRI terms are hypotheses discharged by the runnable `Admissible.pinningOk` (`CertiFri/Stark/Admissible.lean:308-329`). The verifier does not run it; Ix's `Pinned.keyOk` must.
- EP1:
  - Classical: one-shard unpinned `verifyCompactSingleBytes_*` / `verifyBytes_oneShard_*` at lb4 and lb5. The pinned multi-shard model exists only at lb4 (`balanced`, `ultraZk`), not at `fast` or any lb5 preset.
  - QROM: the typed ideal sponge (`PinnedSpongeQuery → PinnedSpongeAns`, XOR oracle) with a unitary adversary. The bound is `24M²/2^128 + 96M³/2^256 + 2Nv/|Y|`.
  - The 64-bit variants add `BatchLogDegLE 23` inside the event, plus `hpreH` and `hk`. Disclosed.
- `v6-zk`:
  - HVZK: exact HVZK of the algebraic view for fixed challenges outside a bad set. `WholeProofPer.Generated.privacy` gives a distinguishing bound for the bincode single-proof bytes after keygen in a programmable RO, conditional on named residual Props (`docs/hiding-zero-knowledge.md:375-420`).
  - Salts: 32 bytes.
  - The whole-proof loss includes `3/p² ≈ 2^-126.4`, so it cannot certify 128-bit hiding. No result covers the Rust prover. All of this is disclosed.

**Q2 Parameter arithmetic** (exact rationals, `params.pl`). θ is the **agreement** fraction (distance `1−θ`). The list bound is `L ≥ ⌊(θ−ρ)/(θ²−ρ)⌋`. This is the correct second-moment Johnson bound when distinct codewords agree on at most `ρn` points, which holds for the decoded degree `≤ 2^k` on `n = 2^{k+lb}`.

| preset | ρ | θ | (θ−ρ)/(θ²−ρ) | claimed L | `−log2(θ^q·2^-pow)` | target `128+0.415` |
|---|---|---|---|---|---|---|
| v6 (2,128,·,20) | 1/4 | 569/1024 | 5.20 | 5 | 128.51 | OK (0.09 margin) |
| v6 | 1/4 | 71/128 | 5.28 | 5 | 128.83 | OK |
| v6 guarded | 1/4 | 553/1024 | 6.97 | 7 | 133.78 vs 133.415 | OK |
| EP1 ultraZk (4,55,·,30) | 1/16 | 37/128 | 10.76 | 10 | 128.48 | OK |
| EP1 balanced (4,58,·,28) | 1/16 | 77/256 | 8.52 | 8 | 128.53 | OK |
| EP1 fast (4,62,·,24) | 1/16 | 79/256 | 7.52 | 7 | 129.17 | OK |
| EP1 bal-133 | 1/16 | 289/1024 | 12.81 | 13 | 133.85 vs 133.415 | OK |
| lb5 ultra (5,44,·,30) | 1/32 | 27/128 | 13.57 | 13 | 128.79 | OK |
| lb5 bal (5,45,·,28) | 1/32 | 109/512 | 12.91 | 12 | 128.43 | OK (0.02 margin) |
| lb5 fast (5,47,·,24) | 1/32 | 109/512 | 12.91 | 12 | 128.90 | OK |

- Query PoW multiplies only the query round (`grindDoomed` on that round). The grinding check is over the transcript state after all prior messages, and I found no double counting.
- Number of circuits: the per-round error does not scale with it. The doomed state is witnessed by one fixed violating circuit, so the union bound runs only over that circuit's L tuples.
- Shards: the error does not scale with S because round-by-round soundness is per challenge.
- Pinning: the union over all pairs uses `B.rows`, the total height over all shards and active circuits (`Admissible.lean:83-85`).
- Columns and openings: these enter as `K = kCol+kOpen ≤ 32` linearly, and `H ≤ 32` linearly. Both caps are enforced at runtime by `tensorCapOk` (`CertiFri/Stark/Verifier.lean:487-492`) and are hypotheses of the theorems, through `SupportedP.cap/two`.
- No conjectured bound is used. Up-to-capacity and ethSTARK conjectures appear nowhere in the theorems; the only non-classical ingredient is C1-4.

**Q3 Coding-theory core.** It is proved in Lean, not assumed. `curveListCA_fp3` derives `CurveListCA Fp3Model curveListThreshold` from `curveListCA_of_fintype_char`, which needs characteristic `p ≥ 2` and `|F| ≤ p⁴`. From it, `batchedLineListCA_of_curveListCA` and `tensor2DMCA_johnson_of_curveListCA` give the tensor and fold MCA. I checked the statements of `stdQroFull_*_uncond(_checked)`, `stdQro64_*_concrete_uncond_checked` and `rbrSound_pcsTensor_johnson_v6_*_full`: none carries a CA, MCA or proximity hypothesis. Their hypotheses are FRI equalities, `sys.admissible`, `pinningOk`, `mainWidthOk`, slot widths, and for the 64-bit forms `hpreH` and `hk`.
- QROM: `Qrom/` contains a compressed-oracle framework and a standard-QRO ↔ compressed-oracle equivalence (`stdQro_eq_compressedOracle_advProb*`), with no custom axioms. The "typed ideal sponge" is a finite typed query domain (field-level messages and Merkle nodes), not BLAKE3 bytes. There is no byte-level QROM (disclosed).

**Q4 Model vs. code.**
- Byte-level classical theorems: they are stated over `Profile.verifyBytesPinnedOf G` (`Proofs/CertiFriProofs/P3/ByteLinkPinned.lean:133-155`).
  - It has the same decoding (`decodeKey`, `decodeClaims`, `decodeMessages`, `decodeBatchPinned`), preamble checks, statement match (`carriesStatement`) and admission checks as the shipped executable.
  - `Profile.verifyBytesPinnedOf_keyedDigest` proves `verifyBytesPinnedOf keyedDigest = Profile.verifyBytesPinned` (`CertiFriP3/VerifyBytes.lean:403`). So the theorems are bytes-in → accept for the executable verifier, with the hash abstracted.
  - `pinnedBatchOf` in the conclusions uses the same `decodeBatchPinned`.
  - Acceptance implies `BatchCoveredPinned` (`verifyBytesPinnedOf_acceptsWith`), so the size bounds of the event are enforced by code.
- QROM theorems: they are about the field-level model `batchPinnedPrunedSpongeAccepts`, and there is no byte link.
- Remaining unproved items: BLAKE3 `derive_key` modes and the byte encoding of field elements (tested only; disclosed). `Refines.lean` covers field refinement only.

**Q5 Hiding.** See Q1. The soundness of the zk variant is proved in the ideal model (`soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed`, J1Zk). The hiding joint PCS needs `logMaxHeight ≤ 31` ("at 32 its α condition fails"). `ZkKey.toSystem` caps `maxLogDegree = 30 − lb`, which discharges it. Byte-level `verifyCompactZkBytes_soundness_v6zk_*` theorems exist. I did not re-derive Ix's 123.7-bit figure.

**Q6 Gates.**
- `ci.yml` runs on every PR and every push to `main`:
  - `scripts/ci.sh lean-build`: `check-options`, then `lake build --wfail` of both packages, then the fixtures, then `check-locks`;
  - `leanchecker` (kernel replay of `CertiFri`, `CertiFriP3`, `CertiFriProofs`);
  - `CheckAxioms`.
- Coverage: the import closure includes every library file (`closure.pl`: 1084 files, unimported only `CertiFriTest.Bench`, `CertiFriTest.BenchFixedKeygen`).
- `CheckAxioms`:
  - builds reverse dependencies over the kernel environment, through types, values, constructors and recursor rules;
  - allows only `propext`, `Classical.choice`, `Quot.sound`;
  - includes a canary.
- Allow-lists:
  - `lock-allow.txt` and `option-allow.txt` are empty.
  - `lock-elision-allow.txt` exempts one name, `shard_goodPinnedMulti_of_doomedL`. Its `⋯` lines are proof arguments, which is benign.
- Locks:
  - They compare `#check @name` pretty-printed text under `#guard_msgs (whitespace := lax)`, plus an awk check that the elided `⋯` are proof terms.
  - Weaknesses: see C1-2 (scope limited to `Audit128/`, no definition locks).
  - `multi-stark/.github/*` is not run by GitHub (stated in `ci.yml`).
  - I could not confirm that CI was green at `784c2b8` (no network, no build).

**Q7 Drift.**
- All cited names exist at `784c2b8`. I checked 34 names in `docs/security.md`, `claims.md` and `stark-parameters.md`: the CertiFRI ones are in CertiFRI and the rest in Ix. The cited meanings match, except C1-1 and C1-3.
- `927cad7` is **not an ancestor** of `784c2b8`: the release was squash-merged. `784c2b8..927cad7` lists 10 commits that exist only on the PR branch. `927cad7` and `0afd393` are tree-identical (empty diff).
- `git diff 927cad7 784c2b8` (57 files, +17,575 −1,285):
  - **Lean executable**: three lb5 presets (`CertiFri/MultiArity.lean`); `KeyChecks.Preset` gains `balancedLb5/ultraZkLb5/fastLb5`, and `pinned` now excludes them; `ZkKeyChecks.sysOk` changes the hard-coded `logBlowup == 4` to `== pre.fri.logBlowup`, so lb5 hiding keys are now admitted. That matches the new theorems: `ZkImportedHyps.hlb` was generalized and the locks updated.
  - **Proofs**: new lb5 theorem files (`CompactSingleLb5`, `UnpinnedMultiLb5`, `KeyChecksCompactSingle`, `VerifyBytesOneShardCompactBits`, the lb5 `JohnsonLogup{,Zk}` sections, QROM compact additions). No pre-existing theorem statement was weakened: the lock diffs are generalizations from `= 4` to `= pre.fri.logBlowup`.
  - **Rust**: the `fri_batching` cap rule changes from `log_blowup >= 4` to `== 4`. That tightens the 38 cap to lb4 only, so lb5 gets 37; Lean's unused `defaultTensorCapExp` still says `4 ≤ lb`. `verifier.rs` gains a timer only. `config.rs`, `pinning.rs` and the CUDA files are prover-side.
  - No change to verifier semantics for the 1-hop presets or inner `v6`.

## Boundary assumptions (for cross-checking with other reports)
- `Admissible.pinningOk`, `System.admissible` and `Admissible.mainWidthOk` are **not run by the CertiFRI verifier**. They must be run on each key by the consumer (`Admissible.lean:316-321`). Ix claims `Pinned.keyOk` discharges them (`SecurityAudit.lean:46-51`). The Ix key-check reviewer should confirm.
- `tensorCapOk` is enforced by the Lean verifier (`H ≤ 32`, `K ≤ 32`). Rust enforces an htensor cap `K + H ≤ 37/38` (`multi-stark/src/p3_adapter/fri_batching.rs:83-99`), which is not the same predicate: for `H < 5`, Rust's rule alone allows `K > 32`. C3 should check that Rust also enforces `K ≤ 32` and `H ≤ 32`, or that keys make this unreachable.
- The lb5 theorems need `logMaxHeight ≤ 31`. This holds because `Key.toSystem` sets `maxLogDegree = 31 − lb` (`CertiFriP3/Wire.lean:873,915`) and the verifier enforces trace heights `≤ maxLogDegree` (C2 should confirm in the shape check).
- Theorems with fixed traces assume `key = keyWith k₀ (fixedRoot sys T)`. The verifier never checks this for pinned-VK flows. Ix docs disclose that the 4-hop flow does not evaluate it.
- `BLAKE3` `derive_key` is idealized as an RO on `(contextKey, payload)`. Context-key injectivity is kernel-checked; the implementation is only tested (`TODO.md:171-177`).
- Statement policy (`validate_preamble`) is not modelled. Messages are an input bound by `carriesStatement`.
- The QROM event contains `BatchCoveredPinned`, and the model verifier does not enforce B itself. Only the byte verifier enforces `P.bounds`.
- No theorem covers adversarially chosen keys (C1-5) or multi-shard lb5 batches (C1-3).

## Verified sound
- No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `extern`, `unsafe` or `partial` in library code. `CheckAxioms` and `check-options` are well constructed and wired into CI. Every library file is in the build closure (C1-9).
- The Johnson list bound formula, and every θ/L/query/PoW combination for the presets listed (table above), including the lb5 presets.
- The CA side conditions at `Hmax = Kmax = 32` for `θ = 569/1024` and `71/128` (C1-4).
- Per-round error independence from the number of circuits and shards; the pinning union bound uses total rows.
- The Ix-cited QROM and classical `uncond/checked` theorems carry no residual coding-theory hypothesis, and their numeric hypotheses are runnable checks.
- The byte-level classical theorems are about the shipped executable `Profile.verifyBytesPinned`, with decoding, bounds and statement matching included.
- QROM experiment structure: the adversary's unitaries are fixed before the average over H, the final measurement covers the full register, and the verifier's queries are counted in `Nv`.
- The `927cad7 → 784c2b8` drift does not weaken any pre-existing statement.

## Coverage
- **Read in depth**:
  - `README.md`, `TODO.md`, `scripts/{CheckAxioms.lean,check-locks.sh,check-options.sh,check-options.awk,check-lock-elisions.awk,ci.sh,*-allow.txt}`, `.github/workflows/ci.yml`;
  - `P3/GoldilocksExt3QromFull.lean` (the v6 and Section 5 theorems), `Qrom/StarkPinnedQrom.lean:3080-3200`;
  - `P3/VerifyBytesPinnedKeyed.lean`, `P3/ByteLinkPinned.lean:120-320`, `P3/TightBoundDefs.lean` header, `TranscriptSimCost.transcriptLoad`;
  - the `CurveListCA`/`BatchedLineListCA` definitions and the threshold definitions;
  - `P3/GoldilocksExt3Soundness.lean:300-505`, `P3/GoldilocksExt3JohnsonPinned.lean:100-160`, the lb5 sections of `JohnsonLogup{,Zk}`/`UnpinnedMultiLb5`;
  - `Admissible.lean` (BatchBounds, pinningOk), `Verifier.lean` (`tensorCapOk`);
  - the `Audit05Qrom64.lean` header; Ix `SecurityAudit.lean:1-140,373-413,3236-3270`, `PinnedSoundness.lean:434-505`, `docs/security.md:1-62,89-129`;
  - the git drift diff.
- **Skimmed**: `docs/hiding-zero-knowledge.md` (structure, loss, open Props), `CurveListCA.lean` proof architecture (not the proof), the `SpongeSoundness` Johnson query lemmas, `Exec/MultiArity` call-site arguments.
- **Not reviewed**:
  - the bodies of the ~940 proof files (I relied on the CI gates; nothing was built, so I cannot confirm the build is green at `784c2b8`);
  - `docs/verified-128-bit-stark-design.md` (3,663 lines), `multi-circuit-johnson-balance.md`, `hiding-shape-soundness.md`, `compact-codec.md`;
  - `scripts/KeyBalanceChecks.lean`, `CompletenessKeyChecks.lean`;
  - the internals of `Qrom/CompressedOracle.lean` and `StdEquiv`;
  - the transcript simulator proofs, the definitions of `CircCFail`/`SelPinned`/`Balanced`;
  - the zk soundness theorem statements and the 123.7-bit derivation;
  - Ix's `OuterSound.lean`/`OuterZkSound.lean`;
  - the shard counts of the 4-hop hop keys.
