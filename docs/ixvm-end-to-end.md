# IxVM end to end: accepted batch proofs to the IxVM consumer statement

This note states what `Ix/Cert/IxVMBridge/` proves about `ix verify` on IxVM claim proofs, what
it assumes, and what it does not cover.

## What the consumer statement means

An accepted IxVM proof does **not** yield "this constant typechecks". The circuit-level
endpoint that is proved is `IxVM.Consistency.CircuitComposed`
(`IxVM.Refinement.Endpoint.circuitComposed`, standard axioms only), and it is a statement about
**two** proofs: a `binding` proof of a claim with digest `dB` and a typing proof of a claim with
digest `dA`. `Consumer2 dA dB` (`Final.lean`) says that there are observed derivations of
`verify_claim(dB)` and of `verify_claim(dA)`, with calls `callsB` and `callsA`, such that
`IxVM.Consistency.ComposedSpec callsA callsB dA dB` holds:

> for the binding claim behind `dB` (a role table address `a`) and a typing claim behind `dA`
> whose context names `a`, and every reader's view of the seeds: either the two runs hashed a
> BLAKE3 collision, relative to the bytes the runs themselves hashed; or the binding run hashed
> table bytes that admit a role table `t` at `a` binding every role, `t`'s validity on every
> group is witnessed by an environment over records the binding run loaded (prelude pinned,
> pinned basis blocks whole, a model), and the typing run's environment extends it, covers the
> claim's seeds and has a model.

In words: **the claimed environment is consistent (it has a model) and the typing run read the
role table the binding run validated.** This is model existence and consistency of the claimed
closure. It is not IxCK typing conformance: the typing-refinement statement
`IxVM.Refinement.VerifyClaimSoundIn` is unproved and documented as false as stated. The collision
alternative is about the hashes of the observed runs, not a closed existential.

## The headline theorems

* **Deterministic step** `Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase`. If a batch preamble
  satisfies CertiFRI's base-field statement `BatchStatementHoldsFieldPlainBase` for the pinned
  key's system and fixed traces, passes Ix's message and row policies, the verifier's height,
  two-adicity and lookup-row checks, and carries exactly the claim of `verify_claim(d)`, then for
  every source statement `P` with `CircuitSound P`, some observed derivation of `verify_claim(d)`
  satisfies `P`.
* **Probabilistic statement** `Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end`
  (`ixvm_two_run_soundness` applied to `circuitComposed`). For the pinned key bytes `vkBytes`:
  1. `verifyBatchBytes vkBytes` accepts only batches that pass Ix's batch checks
     (`batchPolicyOk`) and that CertiFRI's pinned byte-level verifier accepts against keyed
     BLAKE3;
  2. the byte-level verifier reads `vkBytes` as the key generated from its fixed traces `T`;
  3. in the experiment `twoBatchExperiment` (generate the key from `T` with the oracle, run an
     adversary with at most `Q` queries and transcript load at most `W` on its bytes, then verify
     the two batches it outputs against the same oracle):

     `Pr[ both batches accepted (AcceptedIn) ∧ their claims bytes decode to the claims of
     verify_claim(dB) and verify_claim(dA) (ClaimsFor) ∧ ¬ Consumer2 dA dB ]`
     `≤ tightBound S N_T N SQ Q W + tightBound S N_T N SQ (Q + N_V) (W + N_V (S + 1))`,

     with CertiFRI's `tightBound` (`P3/TightBoundDefs.lean`), `S` the shard bound of the key's
     profile, `N_T` the queries of key generation, `N` the pinned verifier's query bound,
     `N_V = N_T + N`.
* **Claims bytes** `claimsFor_ixvmClaimsBytes`: the bytes `ix verify` uses for an IxVM proof of
  `claim`, `ixvmClaimsBytes idx claim`, decode to the claim of `verify_claim` on
  `packDigest (Address.blake3 (Claim.ser claim))`, i.e. `ClaimsFor idx (packDigest …) bytes`.
  This is proved (`serializeClaims` writes the bincode claims encoding), with a fixture `#guard`
  as a cross-check.
* [`ixvm_two_run_soundness_displayed`](../Ix/Cert/IxVMBridge/Displayed.lean)
  applies the same bound to the actual serialized binding and typing claims.
  `Claim.de_ser` proves decoding recovers each well-formed claim.
  `ClaimHashAgreement` assumes Rust and pure Lean BLAKE3 agree on those bytes.
  The statement retains the collision alternative and both accepted runs.

How the bound is obtained (`TwoRun.lean`): the failure event is contained in "the first
verification accepts while its preamble fails the base-field statement, or the second does"
(deterministic step, `consumer2_of_fieldPlainBase`, plus the facts acceptance gives,
`facts_of_accepted`). The second verification's probability is CertiFRI's bound for the
adversary that performs the first verification itself (`advThenVerify`: `N_V` more queries,
`N_V (S + 1)` more load). The first verification's probability is CertiFRI's bound for the
adversary alone: the experiment up to its verdict is a prefix of the two-batch experiment and
every oracle that agrees with the final log agrees with the prefix log (`prob_bind_le_prob`).
The sum replaces the plan's informal `2 ε`.

Every failure event is a probability event of the experiment; no conclusion has a closed
existential escape such as "there is a collision" or "there is an accepting proof".

## Proof route

| Step | File | Content |
|---|---|---|
| CertiFRI pin | `lakefile.lean` | `github.com/argumentcomputer/CertiFRI` @ `d2ea2677e0fbeb3a2954b6945539c57264c8f726` |
| Imported key | `Imported.lean` | tight base-field soundness of `verifyBatchBytes` for the imported pinned key |
| Base-field tables → Aiur traces | `Adapt.lean`, `KeySem.lean`, `Defs.lean` | `StageOneTables` gives sharded `LoweredSystemSatisfied` under `KeyGraphSem`, `FixedTableSem` |
| Several shards | `Sharded*.lean` | sharded ROM validity and memo checker; ROM traces are never concatenated |
| Closure pairs | `Messages.lean` | the batch messages are the MEMSEG preamble ledger of sorted disjoint intervals (signs proved) |
| Budgets | `Budget.lean` | rows ≤ 2^39, ROM entries ≤ 2^39, lookup budget < 2^63 |
| Claims | `ClaimsBytes.lean` | the claims bytes of `ix verify` |
| Composition | `Final.lean`, `TwoRun.lean`, `EndToEnd.lean` | deterministic step, two-batch union bound |
| Axioms | `Audit.lean` | `#print axioms` pins: `propext`, `Classical.choice`, `Quot.sound` |

## Hazards and how they are resolved

* **No output words in the public claim.** `ixvmClaimsBytes` serializes
  `buildClaim idx d #[]`: channel, entry index, eight digest words, no output words. The lowered
  root message includes the output words and the LogUp balance matches messages only up to
  trailing zeros. `verify_claim` returns `()` (`IxVM_A/IxVM_A/Source/IxVM.lean`), so its output has
  no words; the link field `rootEncode` states the trimmed equality and `decoded` that the
  output decodes.
* **Several shards.** A circuit has one trace per shard where it is active; ROM circuits have
  transition constraints, so their traces cannot be concatenated. The Aiur side is restated
  over a list of traces per circuit.
* **Integer vs field multiplicities.** The ledger balances in the field; the integer reading is
  Aiur's `SmallCast` with the lookup budget below `2^63`, from CertiFRI's lookup-row budget.
  CertiFRI's `IntLift`/`keyedWeightOk` route is not used.
* **Trailing zeros.** A claim word equal to zero at the tail is trimmed on both sides; the
  claim item is replaced by the root item through the trimmed ledger.
* **Key graph vs lowering.** The syntactic equation `hsys` of the single-shard bridge is false
  for real keys; it is replaced by the semantic `KeyGraphSem`.
* **Not built on:** `plan_checkMemo_of_field_balance`, `prefixChannelsOk`.

## Hypotheses of the headline theorem

| Hypothesis | Status |
|---|---|
| `decodeKey vkBytes = some key`, `keyOk key` | checked by `verifyBatchBytes` at run time |
| `batchPolicyOk` (message policy, row bound, proof-of-work witnesses) | checked by `verifyBatchBytes`; part of the event `AcceptedIn` |
| trace heights, two-adicity, lookup-row budget, claims of the batch | derived from acceptance (`facts_of_accepted`) |
| `keyedBaseOk`, `keyedPlainOk`, `noFixedOk = false`, `fixedTraceOk`, `hroot`, `logBlowup = 2`, `128 ≤ numQueries`, `queryPowBits = 20` | runnable on the decoded key and `T`; made run-time checks of `ix verify` by the key-pinning work (P0) |
| `ClaimsFor idx d (ixvmClaimsBytes idx claim)` for `d = packDigest (blake3 (ser claim))` | proved (`claimsFor_ixvmClaimsBytes`) |
| `IxVMLink key sys T idx` | for the Lean-computed IxVM key: proved from runnable checks (`ixvmLink_formalKey_of_fastChecks`): `buildExported`, `exportExecution` and `formalKeyOfCert` succeed, `key.toPinnedSystem = some sys`, and `rootChecksB` holds; evaluated on the real IxVM program by `root-checks` (all conjuncts true) |
| the deployed key bytes are the bytes of the Lean-computed key | `key-parity source ixvm` reported `BYTE-EQUAL` on all 1,511,555 bytes of the Rust and Lean Protocol v6 keys at layout 7 (BLAKE3 `d8d4aa1d…32e3`). This equality was checked by execution. |
| random oracle | model assumption: CertiFRI's bound is about an experiment with a uniformly random oracle; reading it for keyed BLAKE3 is the usual heuristic |

`IxVMLink` collects, as one structure, statements about fixed objects only (the key, the
program, its certified compilation `IxVM.CompiledCert`, the fixed traces `T`), never about a
proof or a witness:

* `KeyGraphSem`: for every ring and row, if every zero of a key circuit vanishes, every lowered
  constraint of the corresponding `lowerFullSystem` circuit vanishes, and the key's lookups
  evaluate to the lowered lookups as a multiset;
* `FixedTableSem`: the fixed traces committed by the key hold only encoded map claims of the
  source;
* static plan facts (distinct circuit names, chip enables, ROM and memory widths, the key's
  MEMSEG widths, ROM lane weights);
* the root message of `verify_claim(d)` for every digest: signed, erases to the source message,
  outside the depth names, decodes to `[digestValue d]`, output decodes, trimmed encoding equal
  to the claim, `Shaped.check` and the context check.

For the key Lean computes from a certified compilation of `IxVM.source`
(`FormalKey.buildExported`, `FormalKey.formalKeyOfCert`), `ixvmLink_formalKey`
(`LinkFormalKey.lean`) proves `IxVMLink` and the commitment `hroot` from the key-graph theorems
(`formalKeyOfCert` fails closed unless the key commits to fixed traces) and the root-message facts
(`RootFacts`). `ixvmLink_formalKey_of_fastChecks` (`RootFacts.lean`) derives the root-message
facts from the runnable check `rootChecksB`, which the runner `Tests/Ix/RootChecks.lean` evaluates on
the IxVM certificate. That the deployed key bytes are the bytes of this
Lean-computed key is an evaluated fact (see `docs/key-provenance.md`), not a kernel theorem.

## Not covered

* Typing conformance of the claimed constants (see above).
* Compressed (`IXSTARK6`) proofs and single-source compiled `IxVM`; `Ix/Cert/IxVMBridge/`
  covers hand-written `IxVM` batch proofs only. For Endpoint 1 outer STARK compression
  (`OuterCompact.outerAcceptsStrict`, `OuterSound`, `OuterZkSound`, `OuterTiling2Sound`) and
  the compiled `IxVM` / 4-stage Frontend multi-hop end-to-end stacks (`CompiledIxVMClosureManifest`,
  388 roots across `CompiledIxVMOuterE2E`, `CompiledIxVMOuterExtract`,
  `ConstructiveMultiHopAllShapesE2E`, `FrontendMultiHopE2E`, `CompressWrapMultiHopE2E`,
  `ShippedCompressWrapMultiHopE2E`, `CompiledIxVMOuterQrom`, `CompiledIxVMFullQrom`, and
  `CompiledIxVMShippedOuterQrom`, up to `MAX_AIUR_HOPS = 8`), see
  [ixcc-aiur-compiler.md](ixcc-aiur-compiler.md) and
  [aiur-stark-shrinker-migration.md](aiur-stark-shrinker-migration.md).
