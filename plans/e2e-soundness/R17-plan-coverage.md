# R17: coverage review of PLAN.md

Reviewed: `PLAN.md` (2026-12-17 12:05) against `REPORT.md`, the 26 reviewer reports, D1b, D2, D3,
D4, D5, D6, D7 (12:07, newer than the plan), R10, R11, R12, I2, I4, I5, and the tree
`/home/sam/repos/ix.e2e-soundness` at `29e4825e0`. Read-only; nothing built.

Status words: **COVERED** (a plan step closes it), **PARTIAL** (what is left is stated),
**MISSING** (no plan step or decision owns it), **DONE-BASE** (closed in a base commit
`05f10abcd`/`cf8f56bf3` that the plan does not list), **DOC-ONLY** (closed only by a disclosure,
which the owner's "nothing deferred, theorem per path" standard does not accept on its own).

---

## 0. The most important gaps

1. **Accept paths missing from D4's inventory, and therefore from the plan.**
   - Policy-relaxing release flags of `ix verify`, each an accept path with a different claim
     meaning: `--allow-eval-claim` (the refusal text itself says "no proved normal-form guarantee"),
     `--allow-reveal-claim` (L7), `--allow-contains-claim`, `--allow-binding-claim`,
     `--allow-axioms`, `--allow-assumptions` (conditional roots, D5 Q5),
     `--allow-assumed-binding`, `--allow-custom-binding`, `--allow-custom-literal-support`,
     `--allow-dynamic-circuit` / `--allow-linked-circuit` (shape 17, external VKs; C1-5: no
     CertiFRI theorem covers adversary-chosen keys), `--allow-uncertified-ixvm`, `--allow-legacy`.
     (`Ix/Cli/ClaimPolicy.lean:305-338`, `Ix/Cli/Options.lean:150-151`, `VerifyCmd.lean:374-378`.)
   - `ixck verify-host` / `ix verify-host` (IXHC receipt replay, `Ix/Cli/VerifyHostCmd.lean`; A2-ixck-4).
   - `ix legacy verify` (BN254/BLS12-381 pairing, 0 bits PQ, shipped under `ix legacy`).
   - IxVM-A aggregate branches (`FormalAggregate.lean:245-248`; D5 (e)) and mixed IxVM-A/IxVM-C
     aggregates (R1-3 reasons about "an IxVM-A leaf owns" an axiom an IxVM-C leaf assumes).
   - `ix check` / `ix check vm` prints unproved circuit verdicts (A7-4; `CheckCmd.lean:40`).
2. **D4 paths the plan does not own at all:** AP01/AP02/AP05 (IxVM-A direct: P-1, no theorem joins
   acceptance to the claim; D4 Q5), AP08 (`--qrom64`, P-2/M7), AP10 (dynamic claim), AP11/AP12
   (ElabClaim, G-11), AP18/AP25 (catalog, G-16/G-19), AP22 (zk, O-6), AP24 (legacy, G-18), AP26
   (margin `--root`, G-20), AP30 (`.bytes` exe kind, O-7).
3. **The O-class hypotheses have no plan.** D4 turns O-2/O-5 into closed theorems "by `native_decide`"
   and its non-vacuity modules use `native_decide` and fence `Lean.ofReduceBool`. AGENTS.md §3 bans
   `native_decide` in proof modules, and the owner's goal allows no offline hypothesis. Nothing in
   the plan says how `hFrontDrv … hRom` (Hcomp), `keyChecksPinnedImported`, `outerKeyCheck`,
   `circuitComposed`'s `CircuitSound` premises (O-1) or `ShippedLinkGate.ok` (M9) become kernel-checked
   facts. **O-3 `hRunTrans` (D4 Q1) has no owner**: D7 §10 says "D4's scope", the plan's W5 never
   names it, and D4 says that if it is not closable AP03 cannot be a release path.
4. **Single rotation is inconsistent with W3 and W5.**
   - W3 step 6 commits CI-produced ELF pins, but the new claim ELFs compile in the `ixvm-c` and
     `aggregation-c` key pins (D2 §0). Every later W1/W2 circuit step and the final rotation
     invalidate them; the CI job cannot produce valid pins until keys are rotated.
   - W3 step 7 commits hop 2/3 keys and tiling2 ELF pins before W4's M1 change, which rotates
     exactly those keys (D3 item 1).
   - W5 step 7 non-vacuity "applies the capstone to shipped artifacts" (D4 B.3: pinned VKs plus one
     honest proof per path). Those proofs must be generated after the rotation, by proving runs
     that are themselves heavy; the plan schedules no proof generation and no post-rotation step.
5. **Plan is already stale against D7** (D7 supersedes D1b/D5/D6 where they conflict): W1 ordering
   (D7 needs keys/remap S4 before route S7; plan has route step 2 before remap step 6), the remap
   decision (D7 "dual reading", plan "delete or slot-walk"), capstone target (D7: 2 hypotheses;
   plan: "4 to 5", which itself violates the goal), missing D7 steps S4-advice-closure, S6, S8
   (B2/B3/strict CheckEnv on IxVM-A), S9 (recursor synthesis), S14 (hint audit), P1, P7, P8.
6. **In-tree evidence the plan and D7 ignore on native shortcuts.** D7 §4 says "no performance
   evidence exists in the tree" and plans to disable non-Nat natives on validator 4/11. But
   `Ix/Cli/FormalAggregate.lean:836-843, 932-950` says IxVM-C claims without natives "on real
   environments exceed the record ceiling", and `ix prove --aggregate` refuses multi-shard IxVM-C
   without a binding proof for that reason. Disabling them may be the catastrophic regression rule 4
   excludes. Decision 3 should cite this before M1 is run.
7. **Components the plan never mentions:** Rust BLAKE3 under `@[implemented_by]` on `ixck` and the
   "pure" path (M5; AGENTS §2 forbids unproved `implemented_by` on trusted paths), Lean compiler and
   runtime correctness for the `ix` binary itself (not a named assumption), zero-knowledge variants,
   CertiFRI Rust (`fri_batching.rs` canonical schedule, D3 1d; L24; C2-2), `ChildKnowledgeAfter`
   (knowledge soundness, C1-6) which W2's "two named assumptions" silently drops, the Lean-to-Ixon
   compiler beyond L18 (R2-2 second reader, A3-3 lenient codec, A4-5 CWD-relative cert source),
   IxCC beyond Mode 0x03, and the REPORT "Not covered" list.

---

## 1. Traceability table

### 1.1 REPORT findings

| ID | Plan step | Status | What is left |
|---|---|---|---|
| C1 | base `1f109ec44`; W1 steps 2, 6; pins table | PARTIAL | No step records that C1 was confirmed by execution; D7 S4 has the replay fixture, the plan does not. IxVM-A `KernelModeled` check settled by R12, not cited. Remap copy guard (R12 A1 NEW) only implicit in step 6. |
| H1 | W3 | PARTIAL | Old outer-key-only ELFs stay shipped until step 6 and (D2 S9) "pinned for one release"; composition gap (D2 risk 1) needs W2's capstone, but plan runs W3 in parallel with W2; `ix claim policy FILE` (D2 §8) not in plan; G-25 `Accept.lean` predicate not in plan. |
| M1 | W4 M1 + bridge; base `05f10abcd` (compact codec) | PARTIAL | CertiFRI `fri_batching.rs` reject and rev bump (D3 1d) missing; 1c docstring missing; `--rust-verifier` path removed only via W5 step 4. |
| M2 | W5 step 6 (merge `eb96327d4`) | PARTIAL | `eb96327d4` lives on `sb/mode03-trap-free`; `cf8f56bf3` already edited the same `verifyCellsExeBytesGrounded` body D4 said must come after the merge: expect a semantic conflict, not only the `Cli.lean` label. |
| M3 | W5 step 5, W1 step 8; base `05f10abcd` docs | PARTIAL | `--ixe` mandatory (G-12) not stated; structural-root recompute (G-14) not stated. |
| M4 | base `05f10abcd` (admit on `--elab-proof`) | PARTIAL | No ElabClaim theorem; AP11/AP12 not in plan (G-11). |
| M5 | base `05f10abcd` | DOC-ONLY, MISSING | `Address.admissionHash` still `@[implemented_by Address.blake3]` on `ixck` and pure paths; violates AGENTS §2 "no unproved `implemented_by`". Needs a fix or a named assumption (owner). |
| M6 | W5 step 4 | COVERED | |
| M7 | base docs | DOC-ONLY, MISSING | AP08 keeps P-2. Prove keyed QROM theorem or remove `--qrom64` from release. |
| M8 | base docs | DOC-ONLY | Theorem statements do not mention alias fibers; owner should confirm the conclusion is "modulo alias fibers" and say so in the capstone. |
| M9 | base docs | DOC-ONLY, MISSING | `ShippedLinkGate.ok` and `CheckIxvmFir` are native-evaluated facts feeding O-2; no plan to kernel-check them. |
| L1 | W5 step 3; base `cf8f56bf3` warns | COVERED | |
| L2 | W5 step 4 | COVERED | |
| L3 | W5 step 4 | COVERED | |
| L4 | W5 step 4 | COVERED | |
| L5 | W5 step 4 | COVERED | |
| L6 | base `cf8f56bf3` docs | DOC-ONLY | Tied to the AP08 decision. |
| L7 | none | MISSING | Reveal claims (`--allow-reveal-claim`) are a release accept path with no theorem. |
| L8 | base `cf8f56bf3` | DONE-BASE | |
| L9 | W3 step 7 | PARTIAL | Commits hop keys; in-circuit `key_values` hashing in FixedHop hops 2-4 not addressed; hop-1 key derivation script (D3 Q) missing. |
| L10 | base docs; D4 B.4 generation | COVERED (W5 step 9) | |
| L11 | W3 step 2 | COVERED | |
| L12 | none | MISSING | `docs/security.md` still has no 27/128, 109/512. |
| L13 | W4 rows 1-2 | COVERED | |
| L14 | W4 row 2 | PARTIAL | Only a gate on shipped keys; D3 defers the universal native⇒generic lemma (3-5k lines); shape-17 safety stays CLI policy. Owner forbids deferral. |
| L15 | W4 row 4, W2 step 7 | COVERED | D3 R2 (Lean vs Rust aggregation-c key may differ) unowned. |
| L16 | none | MISSING | `AdmissionSpec.lean:33` still claims "algebraic soundness theorems". |
| L17 | W2 "IxVM-A side" | PARTIAL | D7 §6 already settles the "not yet settled" question (single consumer at a walked record); D3 R5 completeness scan on Init+Std not in plan. |
| L18 | W5 step 8 | PARTIAL | D4 Q4 cost on Mathlib (`--no-certify` mode) not owned. |
| L19 | none | MISSING | `docs/security.md:114`, `docs/cli.md:83` still say `fuel_erase_min = 2^61`. |
| L20 | W5 step 2 | COVERED | Locks before capstones are rewritten (W1/W2) means relocking churn; see §4. |
| L21 | W5 step 7 | PARTIAL | Inherits D4's `native_decide` non-vacuity, banned by AGENTS §3. |
| L22 | W3 step 5 | PARTIAL | D2 §7.4 PR gates (`ep1-pinned-keys` on PRs, `--derive-pins` on PRs, tiling2 nightly) and `KernelReplay --include-deps` not in plan. |
| L23 | none | MISSING | Tamper tests (4-hop header-consistent forgeries, `#[ignore]` real-artifact tests, compact-zk lb5 vector, hiding verifier error paths). |
| L24 | none | MISSING | CertiFRI `System::check_well_formed` max degree / VK digest. |
| L25 | W1 (keys), W2 | COVERED | |
| Info: preprocessing cache | none | MISSING | Rejection-only in Ix; still a cache on the verify path (rule: caches only frame bytes). |
| Info: `curveListCA_fp3` margin | none | MISSING | Should be a named assumption/locked theorem in W5 step 2's CertiFRI list. |
| Info: lenient codec | none | MISSING | Rule 2 says canonicalize: IxVM-C should decode strictly (A3-3). |
| Info: second Ixon reader (R2-2) | none | MISSING | The fidelity capstone (W1 step 9) is about the circuit reader; relying parties and `ix tree` use the host reader. Needs reader-agreement theorem or one reader. |
| Info: three env roots (A14-5) | none | MISSING | |
| Info: stale counts, `--json` | none | MISSING | `ix verify` still has no `--json`. |
| Not covered: IxCK defeq core vs Lean (Nat/String literals) | none | MISSING | Directly relevant to rule 4 ("accepting more than Lean is not acceptable"). |
| Not covered: `aggregation-c` `checkChipEnables` | W4 row 4 | COVERED | |
| Not covered: FixedHop zk mirror; in-circuit admission vs `AdmissionSpec` | none | MISSING | |
| Not covered: IxMP Field/Fixed/Frodo, Ring0, seccomp, DefAsserts checkers, `Encode.lean` REX/VEX | none | MISSING | Usage annotations (`asserts`, `@[in_place]`, `@[unboxed]`) are checked by these. |
| Not covered: 123.7-bit derivation | none | MISSING | |

### 1.2 Reviewer findings that did not reach REPORT

| ID | Gist | Status |
|---|---|---|
| A10-recursion-1 | in-circuit verifier lacks `ld + log2(qd)` bound | MISSING (D3 item 5 retarget to `verifyBytesPinnedWeak` not in plan) |
| A10-recursion-3 | AST pins are callee-presence, not exact; key↔`aggregateProgram` link rests on `check-formal-keys` | MISSING |
| A10-recursion-4 | shape 17 accepts unknown codec; `cert_const` two meanings | MISSING (plan lists shape 17 only as "not reviewed") |
| A11-ep1-1 | nine trusted blobs, three uncommitted | PARTIAL (W3 step 7) |
| A11-ep1-3 | tamper tests die at header checks | MISSING (L23) |
| A11-ep1-5 | 1-hop wide claim check accepts two encodings | PARTIAL (D2 removes CompressWrap disjunct on new entries; old entries remain) |
| A13-verifycli-5 | docstring says table admission relaxes custom binding | MISSING (W5 step 3 may fix) |
| A13-verifycli-6 | "ok:" printed before later failure | MISSING (W5 step 7 verdict layer could fix; not stated) |
| A13-verifycli-8 | catalog `label`/`toolchain` printed unauthenticated | MISSING |
| A3-ixon-2 | Reveal commitment | MISSING (L7) |
| A3-ixon-3 | lenient codec, two addresses for one record | MISSING |
| A3-ixon-4 | envelope tags share bytes with claim tags; registry incomplete | MISSING |
| A3-ixon-5 | Rust `Address::from_hex` panics | MISSING |
| A3-ixon-6 | compile claim `env` root covers addresses only | MISSING |
| A8-aiur-rust-1 / R8-2 | CALL-channel multiplicity; analyser unproved | PARTIAL (L16 doc part missing) |
| A8-aiur-rust-2 | Rust verifier evaluates rebuilt `System`, not decoded key | PARTIAL (only via `--rust-verifier` → `ix dev`; `.internal` mode remains) |
| A8-aiur-rust-3 | `rom.rs` tiling comment | MISSING |
| C1-certifri-theory-4 | 128-bit rests on new thin theorem | MISSING (lock + named) |
| C1-certifri-theory-5 | no theorem for adversary-chosen keys | MISSING (AP10, `--allow-dynamic-circuit`, `--allow-linked-circuit`, `--aggr-mode dynamic`) |
| C1-certifri-theory-6 | knowledge soundness classical/non-constructive only | MISSING (W2/W3 need `ChildKnowledgeAfter`; plan's assumption list omits it) |
| C1-certifri-theory-8 / A12-leanverifier-7 | "124 bits" is hashing work; ~111.5 bits by query count | MISSING (decision on the stated bit level) |
| C2-certifri-diff-2 | Lean transparent `zetaOk` omits Rust check | MISSING |
| C2-certifri-diff-5 | tamper tests Lean-only | MISSING |
| C3-multistark-rust-3 | hiding multiproof verifier no negative tests | MISSING |
| C3-multistark-rust-5 | V5 omits `vk_digest` | MISSING (mark legacy; Ix uses V6+) |
| R2-kernel-deep-2 | second Ixon reader, no theorem | MISSING |
| R2-kernel-deep-4 | unvalidated reader fields; spec digest does not identify kernel | MISSING |
| A9-4 | `WellFounded Dep` already enforced by order | COVERED (W2 step 1) |
| A2-ixck-3 | fidelity only for singleton records | MISSING (AP28 path theorem must cover blocks) |
| A2-ixck-4 | IXHC receipt binds less than consumer assumes | MISSING (path not in D4) |
| A2-ixck-5 | model theorems need `OmegaInaccessibles` | PARTIAL (plan names `OmegaUniverses`; check the two are the same named assumption) |
| A4-compile-3 | Rust role-spec generator dead, check unwired | MISSING |
| A4-compile-4 | unauthenticated compile outputs | MISSING |
| A4-compile-5 | certificate olean resolved from CWD-relative dirs | MISSING (on AP36) |
| A4-compile-6 | `--allow-axioms` cannot tell `∀ p, p` from prelude | MISSING |
| A5-ixcc-4 | tiling2 Route D no CI | PARTIAL (D2 §7.4, not in plan) |
| A5-ixcc-6 | no CPUID gate for `--isa modern` | MISSING (x86 model assumption scope) |
| A5-ixcc-7 | hardening modules on no CLI path | MISSING |
| R7-ixcc-deep-3 | `lzcnt`/`tzcnt`/`popcnt` decodable, never emitted | MISSING |
| A6-ixccaiur-3 | link gates native-evaluated | MISSING (M9/O-2) |
| A6-ixccaiur-4 | ad-hoc preamble parser in row-cap check | MISSING |
| A7-2 | Rust lowering ↔ `lowerFullSystem` summary parity only | MISSING |
| A7-3 | `ix dev codegen --check` warning-only | MISSING |
| A7-5 | elaboration-time `implemented_by`/`unsafe evalTerm` | MISSING (TCB list) |
| R5-rust-only-3 | `.internal` mode Rust-only acceptance | MISSING |
| R1-3 | IxVM-C ignores the claim's `axioms` tree | MISSING (D4 §2.4 lists native axioms in the tree; plan W5 step 5 does not decide whether the circuit checks it, D4 Q2) |
| R3-5 | minor aggregation-shape notes | MISSING (D3 item 5) |
| R4-1 | `ZkKey.paramsOk` 32 vs 31 | MISSING |
| R4-4 | no hiding-field tamper, no lb5 fixture | MISSING (L23) |
| R8-3 | row-weight parity small fixtures; in-circuit weight CI-checked for current `ixvm-c` only | MISSING (must re-run after rotation; extend to `aggregation-c`) |
| R9-3 | slot addresses not tied to advice list | COVERED (W1 keys) |
| A14-6 | release Rust has no overflow checks | COVERED by REPORT verification (`verifier.rs:693` backed) |
| A14-7 / A14-8 | `ixck` vs `ix verify` judgments; docs overstate custom tiling2 | MISSING |
| A1-hygiene-5 | `IxCCArgument` outside CI yet ledger relies on it | MISSING |
| A1-hygiene-8 | `CheckFormal` ceiling defaults missing field to 0 | MISSING |
| A12-leanverifier-4 | MEMSEG closure pairs from proof, policy-checked only | MISSING (needs the segmentation argument named in a path theorem) |
| A12-leanverifier-6 | QROM theorem about ideal-sponge verifier | MISSING (with M7) |

### 1.3 D4 open entries

| ID | Plan step | Status | Left |
|---|---|---|---|
| G-1 | W5 step 7 (implicit) | PARTIAL | `Installed` replacement of IO.Refs never named |
| G-2 | W5 step 9 | COVERED | |
| G-3 | none named | PARTIAL | `decodeKey` evaluation not named |
| G-4 | W5 step 4 | PARTIAL | embedding the default binding proof digest (`Ix.BuildId`) not named |
| G-5, G-6, G-7, G-8, G-15 | W5 step 4 | COVERED | AP21 (2-hop wide) not named |
| G-9 | W5 step 5 | COVERED | |
| G-10 | W5 step 3 | PARTIAL | external VK soundness (C1-5) |
| G-11 | none | MISSING | |
| G-12 | W5 step 5 | PARTIAL | mandatory `--ixe` not stated |
| G-13 | W5 step 5 | PARTIAL | D4 Q2 (does it re-pin the IxVM VK?) unowned |
| G-14 | none named | PARTIAL | |
| G-16 | none | MISSING | |
| G-17 | W3 steps 1, 4 | COVERED | |
| G-18 | none | MISSING | |
| G-19 | none | MISSING | |
| G-20 | none | MISSING | |
| G-21 | W5 step 1 | COVERED | |
| G-22 | W5 step 4 | COVERED | |
| G-23 | base `cf8f56bf3` | DONE-BASE | |
| G-24 | W3 | COVERED | |
| G-25 | none | MISSING | |
| G-26 | W5 step 8 | COVERED | |
| P-1 | none | MISSING | D4 Q5; also undercuts decision 1's premise |
| P-2 | none | MISSING | |
| P-3 | W1 keys + hint erasure, W2 step 9 | COVERED | |
| P-4 | W1 step 7, W2 | COVERED | |
| P-5 | W2 step 9 | COVERED | |
| P-6 | W2 step 1 | COVERED | |
| P-7 | W4 M1 + bridge | COVERED | bridge is the last step; P remains until it lands |
| P-8 | base `cf8f56bf3` (checks) | PARTIAL | theorem conjuncts `ClosureAccepted`/`WrittenHonoured` (D4 §2.6) not in plan |
| P-9 | W5 step 6 | COVERED | |
| O-1 | none | MISSING | |
| O-2 | none | MISSING | |
| O-3 | none | MISSING | |
| O-4 | none | MISSING | refuse non-pinned digests on `--ixvm-vk`/`--aggr-vk` |
| O-5 | W3 step 2 (gate) | PARTIAL | still offline; closed theorem without `native_decide` |
| O-6 | none | MISSING | |
| O-7 | none | MISSING | |

### 1.4 R12 lists

| Item | Plan | Status |
|---|---|---|
| A1 keys = addresses, models compared | W1 step 6 | PARTIAL: plan offers the slot-walk fallback D7 rejected |
| A1 NEW remap copy lacks guard | W1 step 6 | COVERED |
| A2 one route classifier | W1 step 2 | COVERED |
| A3 native modeled `.proj`, no rewrite | W1 steps 3-5 | COVERED |
| A4 one builder, one driver, no promotion | W1 step 7 | PARTIAL: promotion deletion and the S13 proof migration (D7's "biggest risk") not named |
| A5 natives mode asymmetry | W1 open, decision 3 | PARTIAL (see §0.6) |
| A6 advice closure unconditional | none | MISSING |
| A7 no recursor synthesis | none | MISSING |
| A8 fidelity theorem regardless of advice | W1 step 9 | PARTIAL: target 4-5 hypotheses contradicts the goal |
| A9 partition statement without channel | W2 | COVERED |
| A10 deterministic absence | none | MISSING (D7 keeps `Store.absent` as a "ledger assumption"; the plan must say whether that is a hypothesis) |
| B1 raw block refs / L17 refinement | W2 IxVM-A side | PARTIAL |
| B2 IxVM-A unsafe/partial | none | MISSING (D7 S8) |
| B3 IxVM-A owned user axioms | none | MISSING (D7 S8) |
| B4, B6, B8 | n/a | no action |
| B5 IxVM-A grouped natives | none | not adopted by D7; plan silent |
| B7 completeness register | W1 step 1 | COVERED |
| C differential gate | W1 step 1 | PARTIAL: nightly Init/Std corpus (C.4) not in plan; see §4.2 on stale pinned IxVM-C |

### 1.5 Open questions in the design notes

| Note / Q | Plan owner | Status |
|---|---|---|
| D1b §D residual `ConstCoherent` audit | none (D7 S14) | MISSING |
| D1b §C.1 With→`.empty` congruences | W1 step 9 implicit | PARTIAL |
| D1b `valR`/`valE` | W1 step 5 | COVERED (moot) |
| D1b `checkProjShape` forces `pty`? | W1 step 3 | COVERED (moot) |
| D2 9.1 composition gap | W3 step 8 | PARTIAL (needs W2 capstone first) |
| D2 9.2 re-pin cascade | none | MISSING |
| D2 9.3 ELF compile peak RAM | none | MISSING |
| D2 9.4 `ep1Tiling2OuterClaims32` grounded-compile risk | none | MISSING |
| D2 9.5 `--rust-verifier` binding | W5 step 4 | COVERED |
| D2 9.6 `InnerAggrKeyBound` evaluator | W2 step 7 | COVERED |
| D2 9.7 L9 hop trust | W3 step 7 | PARTIAL |
| D2 9.8 `ShippedNarrowHop` profile | none | MISSING |
| D3 R1 rotation hardware/python3 | §7 | COVERED (acknowledged) |
| D3 R2 Lean vs Rust aggregation-c key | none | MISSING |
| D3 R3 C1 already reddens ensure-ixvm-c | §7 | COVERED |
| D3 R4 `--fixed-a` may fail → extra rotation | none | MISSING |
| D3 R5 L17 completeness corpus | none | MISSING |
| D3 R6 RAM unmeasured | §3 rule | PARTIAL |
| D3 Q hop-1 key derivation script | none | MISSING |
| D4 Q1 `hRunTrans` | none | MISSING |
| D4 Q2 native-axiom classification and VK | none | MISSING |
| D4 Q3 P-3/4/5 host vs circuit | W1/W2 via D7 | COVERED |
| D4 Q4 C7 cost | none | MISSING |
| D4 Q5 P-1 | none | MISSING |
| D4 Risk 1 extraction completeness | §9 | COVERED |
| D4 Risk 2 fingerprint churn | none | MISSING (minor) |
| D4 Risk 3 cdecc/SDF composition | none | MISSING |
| D4 Risk 4 EP1 re-pin coordination | W3 | PARTIAL |
| D5 Q1 shape 17 | §9 "not yet reviewed" | PARTIAL (no step) |
| D5 Q2 structural refinement exists? | W2 step 2 | COVERED |
| D5 Q3 IxCK weakening along `installIdempSpec` | none | MISSING (D7 Q-P1) |
| D5 Q4 `valR` conversion invariance | W1 step 5 | COVERED (moot) |
| D5 Q5 meaning of conditional roots | none | MISSING (owner) |
| D5 Q6 deterministic projection-table/Nat-op builders | W1 step 7 | PARTIAL |
| D5 (e) remove IxVM-A sharding vs keep | decision 2 | COVERED |
| D5 §0 `disjoint(Sout, Aout)` hygiene | none | MISSING (owner; rotates aggregation keys) |
| D6 Q1 literal goal (2) | decisions table | COVERED |
| D6 Q2 `AnnotOk` `.proj` output-only | none | MISSING |
| D6 Q3 IxVM-A elaborate too | none | MISSING (owner) |
| D6 Q4 `nativeParts?FO` ≡ `block_is_modeled` ≡ `blockIsModeled` | W1 step 2 | PARTIAL (IxVM-A side, D7 P8, missing) |
| D6 Q5 `preAnnotated` skips annotation | none | MISSING |
| D6 Q6 honest producer `proj_i` shape | W1 open | COVERED |
| D6 Q7 | — | moot |
| D6 Q8 `Model.restrict` keeps projFn keys | none | MISSING |
| R10 open `pty` | W1 step 3 | COVERED |
| R10 eta/unitlike from shape | W1 step 3 | COVERED |
| R11 §6 confirm against Lean | none | MISSING (plan lists it as "read only") |
| I2 §6 `claimedEnv` filters only `.aux` | W1 step 9 | PARTIAL: D7's `pub` is the same name filter I2 flagged; sound only if S4's dual reading lands |
| I2 §7 honest e2e params, Bool completeness | W1 step 10 | COVERED |
| I2 §7 helper collisions at Mathlib scale | none | MISSING (minor) |
| I4 FinalCheck proof vs differing env | W1 step 3 | COVERED (moot) |
| I4 dependent-field probe | — | moot |
| I5 stale manifests | §7 | COVERED |
| D7 Q-S4, Q-S5, Q-S7, Q-S9, Q-P1, Q-P8, M1 | W1 "open" | PARTIAL: plan names two of them |

---

## 2. Accept paths after the plan

"Leftover" lists hypotheses that are not the executed accept or a named crypto/set-theory assumption.

| AP | Covering theorem after plan | Leftover |
|---|---|---|
| AP01 IxVM-A direct, `--binding-proof` | none written (P-1) | no theorem; O-1 `CircuitSound` premises |
| AP02 IxVM-A default binding | none | as AP01 |
| AP03 compiled IxVM-C direct | `verify_leaf_fidelity` ∘ cdecc ∘ SDF (W1 step 9, W5 step 7) | Hcomp O-set, `hRunTrans` (possibly P), `hkc`; composition bridge (D4 Risk 3) |
| AP04 compiled `--ixvm-vk` | as AP03 | plus O-4 (`checkFixed` never runs) |
| AP05 IxVM-A `--ixvm-vk` | none | as AP01 + O-4 |
| AP06 `--rust-verifier` | moved under `ix dev` (W5 step 4) | covered by removal |
| AP07 `--dev-keys` | moved under `ix dev` | covered by removal |
| AP08 `--qrom64` | QROM theorem with unbound fixed columns | P-2; plan silent |
| AP09 `--ixe/--ixes` | AP03 + `coverage_root` | depends on W5 step 5 detail |
| AP10 `--dynamic-claim` | none | no theorem for prover-chosen keys (C1-5) |
| AP11/AP12 ElabClaim | none | no theorem; plan silent |
| AP13 aggregate no `--ixe` | `verify_aggregate_sound` (W2) | root names no set unless `--ixe` mandatory (G-12 not stated); `ChildKnowledgeAfter` unnamed |
| AP14/AP15 | W2 + coverage | G-14 structural recompute not stated |
| AP16 `--aggr-vk` | W2 | O-4 |
| AP17 fixed mode | W2 step 7 closes `linkA` | env var removed (W5 step 4) |
| AP18 catalog `--ixc` | `aggregated_root_catalog_sound` | G-16; plan silent |
| AP19 IXSTARK6 1-hop | W3 shared function + outer theorem | O-5 offline; `ChildKnowledgeAfter`; L10 notice |
| AP20 tiling2 | W3 + W4 | P-7 until the bridge; `ShippedHopsBindPins` evaluator; L9 in-circuit |
| AP21 2-hop wide | `ix dev` per D4 | plan does not name it |
| AP22 zk variants | none | O-6; plan silent |
| AP23 `--rust-verifier` shrunk | `ix dev` | covered by removal |
| AP24 legacy l3/AiurCompression | none | G-18; also `--allow-legacy` is a release flag |
| AP25 `ix catalog verify` | none | Rust-only verdict (G-19) |
| AP26 `ix margin verify --root` | none | unverified root, exit 0 (G-20) |
| AP27 `ix margin verify --proof` | as AP13/19/03 | coverage |
| AP28 `ixck` whole | `HostAdmission.Checked` + `model_exists` | Rust BLAKE3 by `implemented_by` (M5); singleton-only fidelity (A2-3); IxCK changes in W1 force re-proof |
| AP29 `ixck --consts` | exit 4 (W5 step 4) | covered by removal |
| AP30 verify-exe 0x01/0x02 | `shipped_of_verifyExeBytesCertified` | O-7 `.bytes` kind; plan silent |
| AP31 verify-exe 0x03 | `cellsGrounded_shipped_sound` | statement lacks `ClosureAccepted`/`WrittenHonoured` |
| AP32 0x03 `certOkT` | merged into AP31 (W5 step 6) | covered |
| AP33 `--nat-cells` non-0x03 | fails closed (`cf8f56bf3`) | covered |
| AP34 EP1 ELF compact/balanced | new claim entries (W3) | old entries still shipped; G-25; O-5 |
| AP35 EP1 ELF tiling2 | as AP34 | plus P-7, `ShippedHopsBindPins` |
| AP36 `ix compile` | `compileWritten_sound` (W5 step 8) | Q4 cost; CWD-relative cert source (A4-5) |
| new: `--allow-eval/reveal/contains/binding-claim` | none | each needs a theorem or `ix dev` |
| new: `--allow-axioms`, `--allow-assumptions`, `--allow-assumed-binding`, `--allow-custom-binding`, `--allow-custom-literal-support` | W2/W5 partly | conditional meanings (D5 Q5) not defined in the plan |
| new: `--allow-dynamic-circuit`, `--allow-linked-circuit` (shape 17) | none | external VKs; A10-4 codec; L14 |
| new: `--allow-uncertified-ixvm` | none | unpinned artifact |
| new: `ixck verify-host` / `ix verify-host` | none | receipt semantics (A2-4) |
| new: `ix legacy verify` (pairing) | none | 0-bit PQ; not production but shipped |
| new: IxVM-A aggregate; mixed-backend aggregate | W2 IxVM-A side (partial) | no capstone named; R1-3 cross-backend axiom path |
| new: `ix check vm` verdict | none | unproved verdict; mark non-accept |

Paths with no theorem after the plan: AP01, AP02, AP05, AP08 (P), AP10, AP11, AP12, AP18,
AP22, AP24, AP25, AP26, AP30-bytes, plus every "new" row. Paths with offline or prover-input
hypotheses after the plan: AP03, AP04, AP16, AP19, AP20, AP34, AP35. Paths with a check in
unverified code after the plan: AP28 (Rust BLAKE3), AP36 (cert source), AP25, AP26.

---

## 3. Components

| Component | Plan coverage |
|---|---|
| Ix elaboration (`ix elab`, ElabClaim) | **omitted** (AP11/12, A4-6, A7-5) |
| Usage annotations (`asserts`, `@[in_place]`, `@[unboxed]`, `fieldModes`) | **omitted** (REPORT "not covered"; R2-4: reader ignores them) |
| Lean-to-Ixon compiler | L18 only (W5 step 8); R2-2, A3-3/4/6, A4-3/4/5, M8 statement **omitted** |
| IxCC to x86, all cert modes | Mode 0x03 only (W5 step 6); 0x01/0x02 bytes kind (O-7), CPUID (A5-6), hardening (A5-7), encoders (not covered) **omitted** |
| Route D | W3 only for EP1; Route D theorem itself (`tools/VerifyRouteD.lean`) not reviewed |
| IxCC-to-Aiur (IxCCAiur compile of IxVM-C) | **omitted**: `hRunTrans`, `hFrontDrv`, `hLinkDrv`, `hStrict`, `hBind`, `ShippedLinkGate` (M9), L19 |
| Aiur codegen | **omitted**: A7-2, A7-3, L16, R8-3 |
| Rust prover | prover-side; **omitted**: proof generation for non-vacuity fixtures |
| Rust verifier paths | AP06/AP23 moved; AP25 catalog, `.internal` mode (R5-3), A8-2 **omitted** |
| CertiFRI theorems consumed, locks | W5 step 2 |
| CertiFRI QROM bound | **omitted** (M7, A12-6) |
| CertiFRI Rust | **omitted** (D3 1d, L24, C2-2, C3-3, C3-5, R4-1) |
| Recursion circuit | W4 (M1, L13-15); A10-1, A10-3, A10-4 **omitted** |
| Shrinker ladder | W3/W4; L9 in-circuit, A11-5, L23 **omitted** |
| Zero-knowledge variants | **omitted** (AP22, O-6, R4-*, C3-3, L23 zk) |
| `ixck` | W5 step 4 (exit codes); M5, A2-3, A2-4 **omitted** |
| Host admission | locks only (W5 step 2); `verify-host` path **omitted** |
| Key generation | W4 keygen refusal; hop-1 derivation script (D3 Q), D3 R2 parity, A8-2 **omitted** |
| CLI defaults | default backend (decision 1) only; `ix compile`, `ix prove`, `ix compress`, `ixcc compile`, `verify-exe` level defaults **not stated** |
| Lean compiler/runtime of the `ix` binary | **not a named assumption** |

---

## 4. Sequencing and dependency errors

1. **W3 pins before the rotation (fatal to "rotate once").** D2 §0: the claim ELFs compile in
   `ixvm-c` and `aggregation-c` pins. W3 "ends with CI-built ELF pins" in parallel with W2, before
   W4 M1 and before the single rotation. The pins can only be produced after rotation (i) and, for
   tiling2, after (ii)-(iii). Also Route D `envRoot` comes from `ix compile` of the theorem closure,
   so W5 step 8 (compiler) and W1 step 5 (producer emits projection models) may move it.
2. **Stale IxVM-C artifact in gate v1.** D7 S1 runs "both pinned artifacts". The pinned `ixvm-c`
   predates C1 and every W1 step, so v1 compares IxVM-A against code no longer on the branch until
   S15. Only v2 (native `verify`) tests the branch; the plan does not say which.
3. **W1 internal order.** Plan: route (2) → one checker (3) → `.proj` (4) → delete rewrites (5) →
   remap/keys (6) → builder (7) → CheckEnv (8). D7: keys S4 → CheckEnv S5 → natives S6 → route S7
   (depends S4) → IxVM-A S8 → recursor S9 → checker S10 → annotation/deletion S11 → builder S12
   (depends S11, S6) → driver S13 → hints S14. Following the plan's table breaks S7's and S12's
   dependencies.
4. **W3 step 8 needs W2's capstone** (root-claim semantics; D2 §4.3), but §6 runs W3 in parallel
   with W2.
5. **W2 step 6 depends on decision 3** (natives), which is gated on a measurement nobody schedules.
6. **W5 step 2 locks capstones that W1 and W2 then restate or delete** (D5 §3 deletion list), so
   locks churn; lock after W2 step 9.
7. **W5 step 6 vs `cf8f56bf3`.** D4 required C6 after the `eb96327d4` merge because both edit
   `verifyCellsExeBytesGrounded` and `_parts`; `cf8f56bf3` already did C6 first.
8. **W5 step 5 classification may re-pin the IxVM VK or change claim digests (D4 Q2)** and must
   precede the rotation; §6 does not place it.
9. **Shared files.** W4 keygen refusal and W5 step 4 both edit `Ix/Cli/FormalAiur.lean`; W3 step 4,
   W5 step 5 and W5 step 7 all rewrite `FormalAggregate.lean`/`VerifyCmd.lean`; W1 step 7 and W2
   step 5 both edit `ClaimVerify.lean` builders and `ConditionalSound`; W1 step 9 and W2 both edit
   `CompiledChain.lean`, `VerifySemantics.lean`, `PartitionGlue.lean`. §6 item 2's "different files"
   holds only for W5 steps 1-3.
10. **Non-vacuity needs post-rotation proofs** (§0.4). No step generates them, and generating them
    is a heavy proving run that §3's 30-minute rule does not cover.
11. **IxCK edits (W1 steps 2-5) change `ixck`** (AP28). Its path theorem and any IxCK-dependent
    IxCC certificate must follow W1; whether ELF bytes move with IxCK is unverified.
12. **D3 R4** (`--fixed-a` may fail) can force an `aggregation-a` template fix: a circuit change
    that W4 lists as "no key change".
13. **Ambiguity on `aggregation-c`.** D3 says it embeds the `ixvm-c` VK; D5/D7 say only its
    `allowed` blob changes. If the VK changes, hop 1, the 1-hop shrinkers and all ELFs rotate too,
    and the §7 table is incomplete.

---

## 5. Wrong or unsupported claims in the plan

| Plan text | Problem |
|---|---|
| §4 "five local commits" and the "Done so far" table | Matches `git log` (`bc0bd5f31`, `bd5dc3815`, `2d8ec6b8a`, `fcd722b1a`, `29e4825e0`; 9,280 deletions; 197 definitions). But the table omits `05f10abcd` and `cf8f56bf3`, which close or disclose H1 (scripts), M1 (Rust codec), M2-M9 (docs), L1, L6, L8, L10, G-23, P-8 (checks). The traceability above depends on them. `29e4825e0` also says the closure manifests and `ixvm-c.pin.json` need regeneration: the "copy deletion" row in §7 is correct. |
| §4 "Replaced by slot reachability" | Superseded by D7 §1 (dual reading, no walk). |
| §4 "advice-isolation check would have rejected honest proofs" | I2 measured the producer; I2 §7 says verify itself was not run. |
| W1 step 9 "Target 4 to 5 hypotheses" | D7 §8 targets 2; anything above `hΩ, hV` violates §1's goal. |
| W1 step 6 "delete the remap ... otherwise confine with slot checks" | D7 decided neither. |
| W2 "two named assumptions" | Recursive aggregation needs knowledge soundness (`ChildKnowledgeAfter`; C1-6 says only a non-constructive classical extractor exists and QROM gives plain soundness). The goal's named list omits it. |
| W2 "not yet settled that the unconditional check is enough" | D7 §6 settles it (one consumer at a walked record; `get_ci` has no `Muts` arm), with residual Q-P8. |
| W4 "Bridge ... no key change" | True, but P-7 remains until it lands, and §6 puts it last; AP20/AP35 keep a P hypothesis all the way. |
| W4 "IxVM-A child-key check in CI, no key change" | D3 R4: may fail and force a rotation. |
| W5 "26 checks in unverified glue, 9 assumptions, 7 offline" | Correct count of D4, but D4's inventory misses ~15 paths (§2 "new" rows). |
| W5 step 6 "partly done by the other agent in `cf8f56bf3`" | The claim-side checks are done; the theorem conjuncts are not. |
| §1 named assumptions "x86 machine model" | Covers IxCC executables, not the Lean-compiled `ix`/`ixck` binaries, whose correctness rests on the Lean compiler, runtime and Rust FFI (M5). Unnamed. |
| §7 "Route D pins alone may fit locally" | D2 says only with a warm `.lake`; D3 says every worktree was cold. Now `ix.e2e-soundness/.lake` exists, but the root Mathlib build state is unverified. |
| §8 decision 1 "IxVM-A ... has the stronger theorem today" | Its theorem is about circuit runs; D4 P-1/Q5: no theorem joins IxVM-A acceptance to the claim. Neither backend has an accept-path theorem. |
| §3 "IxVM-A's sharded path ... the oracle for a differential gate" | The gate runs execution mode; the sharded IxVM-A *capstone* (P8) is not in the plan. |
| §9 "Not yet reviewed: shape 17" | A10-4 reviewed part of it (codec fallthrough, `cert_const` ambiguity). |

---

## 6. Decisions

**The plan should ask, and does not:**
1. Which policy-relaxing flags (§2 "new" rows) stay release accept paths, each with a theorem, and
   which move under `ix dev`. Especially eval, reveal, contains, ElabClaim, dynamic/linked circuits,
   uncertified IxVM, legacy.
2. `--qrom64`: prove a keyed QROM theorem or drop it from release (M7, P-2).
3. `ChildKnowledgeAfter` as a named assumption, and which bit level the release states
   (124 hashing-work bits vs ~111.5 query bits, C1-8/A12-7).
4. Trust in the `ix`/`ixck` binaries: name Lean compiler/runtime and Rust BLAKE3 as assumptions,
   or remove `implemented_by` from trusted paths (M5) at a performance cost.
5. How O-class facts become closed theorems given AGENTS §3's `native_decide` ban (kernel
   `decide` on a 317-circuit key build may be infeasible). If infeasible, the goal is unattainable
   for AP03/AP19/AP20 as stated.
6. Old EP1 ELF profiles: withdraw at release or keep pinned one release (D2 S9).
7. Meaning of conditional roots printed as accepted (D5 Q5).
8. `disjoint(Sout, Aout)` in `ix_aggr` (D5 §0): rotates aggregation keys, must go in the batch or never.
9. Mixed IxVM-A/IxVM-C aggregates: allowed or refused.
10. Whether IxVM-A also elaborates modeled `.proj` (D6 Q3).
11. `ix catalog verify`, `ix margin verify --root`, `ix legacy verify`: keep, relabel or remove.
12. Hop-1 key derivation script in the rotation (D3 Q).

**Asked, but the evidence already settles:**
- Decision 4 (`CheckEnv` containment): rule 4 allows rejecting more than Lean; D7 §5a decided it and
  only a completeness scan remains.
- Decision 2 (keep IxVM-A sharding): D7 and R12 settle it unless the owner disagrees; D5 (e) is
  superseded.
- Decision 3 (natives): not settled as framed. The in-tree record-ceiling evidence
  (`FormalAggregate.lean:836-843, 932-950`) points toward keeping them and proving
  `bindingDischarge_primEqnEnv` (D5 (d)), not toward disabling them.
- Decision 1 (default backend): its premise is false (no accept-path theorem on either backend);
  reframe as "which backend gets the path theorem first".
