# W1: What public Lean 4 repositories tell agents about writing proofs

Survey date: 2026-12-17. Files were read through `gh api .../contents` (the default branch at that date). The date given is the last commit that touched the path. Only public repository names, paths and generic search terms went to GitHub. GitHub code search hit its rate limit during the sweep (10 queries a minute), so the owner-by-owner filename search was done in two paced passes. Even so, the `AGENTS.md` searches for AlexKontorovich, HEPLean, awslabs and argumentcomputer were refused. PNT+ was then read directly instead. argumentcomputer was not surveyed. "none found" means the repository root and `gh search code --filename` turned up no agent or AI instruction file.

## 1. Sources

| Repository | File | Date (path commit) | What it is | Relevance |
|---|---|---|---|---|
| Verified-zkEVM/VCVio | AGENTS.md (CLAUDE.md is a symlink to it), docs/agents/crypto.md, docs/agents/gotchas.md | 86cdb893, 2026-12-16 | Crypto proofs plus FFI. Zero-debt axiom sweep, kernel-bypass scan, `leanchecker --fresh`, init sweep, "name the reduction" | high |
| Verified-zkEVM/evm-asm | AGENTS.md, CLAUDE.md, scripts/check-statement-tamper.sh | 485b0d67, 2026-09-01 | Verified RISC-V guest. Blocking and advisory gate tiers, statement-tamper check, honest proof-tier rubric | high |
| Verified-zkEVM/riscv-zkvm | AGENTS.md, docs/validation.md | 6ac134fa, 2026-11-15 | Sail extraction to a computable model. Generated-file pin, forbidden-tactic scan, documented 7-axiom allowlist | high |
| Verified-zkEVM/leanerVM | AGENTS.md | a9b475f2, 2026-11-06 | zkVM. Reviews statements independently of proofs, requires inhabitants and mutation tests, treats native code as an implementation boundary | high |
| Verified-zkEVM/ArkLib | AGENTS.md, docs/wiki/README.md | 11a3ee4b, 2026-12-11 | SNARK theory. No-allowlist sorry gate, bans budget and linter `set_option`s | high |
| Verified-zkEVM/CompPoly | AGENTS.md (= CLAUDE.md) | 59b32c9b, 2026-12-06 | Computable polynomials. TCB policy, `axiomsweep` plus `kernelreplay`, `@[extern]` C caveat, refinement-theorem robustness | high |
| Verified-zkEVM/clean | AGENTS.md (= CLAUDE.md), REVIEWERS.md | 91109159, 2026-11-20 | zk circuit DSL. Spec must state meaning rather than restate constraints, subcircuit proof boundaries | high |
| Verified-zkEVM/PolyFun | AGENTS.md (= CLAUDE.md) | 3004f89b, 2026-12-11 | Same zero-debt and no-linter-disable policy as VCVio | medium |
| NethermindEth/LeanCIL | AGENTS.md, docs/SOUNDNESS.md | c30f6fd3, 2026-11-27 | Proofs about compiled .NET CIL. Never weaken a contract, `#print axioms` under `#guard_msgs`, a trusted-component table | high |
| teorth/IEANTN | CLAUDE.md (AGENTS.md points to it) | e491f439, 2026-11-23 | Claim graph. Challenge/solution split, Comparator receipts, statement fingerprints, junk-value warnings | high |
| google-deepmind/formal-conjectures | AGENTS.md, PROOFS.md, STATEMENTS.md | 3461ccdc, 2026-12-09 | Statement repository. Statement-review checklist, `#print axioms` before any "proved" claim | high |
| google-deepmind/formal-papers | AGENTS.md, .agents/skills/formalize/SKILL.md | 7715d508, 2026-12-09 | Paper formalisation. `lake exe axioms` gate, non-vacuity witnesses, protected paths | medium |
| leanprover/lean4 | AGENTS.md (→ .claude/CLAUDE.md) | 3e9ed3c2, 2026-04-18 | Compiler. "Never report success" without a build and tests, ask before cleanup | medium |
| leanprover/cslib | AGENTS.md | 78638984, 2026-10-21 | CS library. MCP-first iteration, full CI sequence (`--wfail`) before commit | medium |
| leanprover/skills | skills/lean-proof/SKILL.md, skills/mathlib-review/SKILL.md, .claude/CLAUDE.md | default branch 2026-12-17 | Official Lean agent skills | medium |
| leanprover/lean4 (Lake) | src/lake/Lake/CLI/Help.lean (`lake check`, `lake comparator`) | 2d131c26, 2026-12-14 | Core tool help text | high (tooling) |
| leanprover/comparator, leanprover/lean4checker | README.md | default branch 2026-12-17 | Both deprecated in favour of the core tools | high (tooling) |
| leanprover-community/axiom-audit | README.md (local clone, updated) | 9f7d1e5, 2026-12-17 | Axiom-allowlist auditor | high (tooling) |
| leanprover/lean-action | action.yml (local clone, updated) | 498ce70, 2026-11-06 | CI inputs `axiom-audit`, `leanchecker`, `nanoda` | high (tooling) |
| anthropics/FlashProve | AGENTS.md | 9e2bdd8f, 2026-10-30 | ZK proofs of inference with a Lean-verified verifier (marked "not maintained"). Says what a pass does not show, keeps proved and tested parts apart, "never edit a source file to change a result" | medium |
| leanprover-community/physlib | AGENTS.md, AI-POLICY.md | 30bf43cb, 2026-12-08 | Bans `True` fields and `∃…, True`, tags `ofReduceBool` with `@[pseudo]`, human certifies meaning | medium |
| leanprover-community/riemann-hypothesis | AGENTS.md | 2fe723f5, 2026-12-10 | Don't drop conclusions, don't claim a build | medium |
| AlexKontorovich/PrimeNumberTheoremAnd | CONTRIBUTING.md, PULL_REQUEST_STYLE.md §7, §8, §13, antipatterns | default branch 2026-12-17 | AI-assisted contribution rules, "diverged statement" antipattern | medium |
| cameronfreer/lean4-skills | plugins/lean4/GUARDRAILS.md, skills/lean4/SKILL.md, references/cycle-engine.md | 2026-11-08 | Community skill pack. Header fence, statement preservation, regression gates | medium |
| leanprover/human-eval-lean | CLAUDE.md | default branch 2026-12-17 | Implementation-versus-spec benchmark. Spec must make no logical leaps | medium |
| opencompl/EffectSSA | CLAUDE.md | default branch 2026-12-17 | Marks LLM-generated statements and definitions | low |
| leanprover-community/mathlib4 | .github/CONTRIBUTING.md, PR template, plus site community_guidelines.md | default branch 2026-12-17 | No agent file. The only rule is not to post LLM-written comments | low |
| leanprover/hex, hex-lll, lean-eval, nauty-ffi, illuminate, lean-vir, lean-beam, verso-blueprint, lean-workbench | AGENTS.md | default branch 2026-12-17 | Repo-family notes, warnings-as-follow-up, tooling workflow | low |
| project-numina/numina-lean-agent | CLAUDE.md | default branch 2026-12-17 | Tool and environment pointers only | low |
| GaloisInc/fvspec | AGENTS.md | default branch 2026-12-17 | Benchmark. "`def` with `sorry` (not `axiom`)" | low |
| ImperialCollegeLondon/FLT, cedar-policy/cedar-spec, strata-org/Strata, leanprover/LNSym, leanprover/SampCert, teorth/equational_theories, teorth/analysis, leanprover/reference-manual | CONTRIBUTING.md | default branch 2026-12-17 | No AI or proof-integrity rules relevant here | low (none found) |
| leanprover-community batteries, aesop, repl; opencompl/lean-mlir; math-inc/strongpnt; harmonic-ai; morph-labs; openai; anthropics; facebookresearch; lean-dojo (only ITPEval docs) | — | — | none found | — |

## 2. Rules by theme

### T1. Keeping proofs from drifting (sorry, axioms, escapes)
- **Zero `sorryAx` on main, no allowlist.** ArkLib: "nothing that depends on `sorryAx` may merge into `main` … The gate has no allowlist." VCVio and CompPoly say the same: "There is no baseline or allowlist." evm-asm runs `axiomsweep` against a committed baseline in advisory mode, which is a deliberate weaker variant (see T7).
- **Allowed axioms are the standard three.** ArkLib: "New declarations may depend only on a subset of `propext`, `Classical.choice`, and `Quot.sound`. Do not add custom axioms or native-compiler trust dependencies." The same rule appears in leanerVM, PolyFun, formal-papers and LeanCIL. riscv-zkvm allows 7 axioms (3 standard plus 4 Sail platform axioms) and keeps the list in `scripts/AxiomSweep.lean` together with its prose table: "change the two together."
- **No `native_decide` or `bv_decide`.** CompPoly: "`native_decide` is forbidden. The project must not depend on `Lean.ofReduceBool`." evm-asm and riscv-zkvm enforce this with a source scan that "covers the **generated** … tree too". LeanCIL rejects native-evaluation tactics. VCVio notes that `native_decide` "mints per-declaration `._native.` axioms", so the sweep catches it.
- **The kernel-bypass routes are invisible to the axiom sweep.** VCVio: "The sweep cannot see a declaration added with `debug.skipKernelTC` set, or through `addDeclWithoutChecking` or `addDeclCore`", so `check-kernel-bypass.py` scans the source for them. VCVio also notes that `leanchecker` replay skips `unsafe` and `partial` constants.
- **`@[extern]` C stands outside the proof.** CompPoly: "Compiled results also depend on the C matching those definitions". A smoke test checks agreement, and a build flag (`-KpackedWordExterns=false`) runs the Lean definitions instead.
- **No budget or linter escapes.** ArkLib: "`set_option maxHeartbeats`, `maxRecDepth` and `synthInstance.*` are rejected by the source-policy gate, as are the `linter`, `pp`, `profiler` and `trace` option families. Make a slow proof cheaper instead." clean: "Never modify maxHeartbeats." VCVio: "Do not disable linters to silence errors." evm-asm puts heartbeats in an approved list "at its exact value — a dumb substring scan". leanerVM: "Do not override repository-wide linter or implicit-variable options in source."
- **`autoImplicit = false` globally.** ArkLib, VCVio and leanerVM. VCVio says not to repeat it per file.
- **No `axiom`, `opaque` or `constant` declarations.** formal-conjectures STATEMENTS.md: "Never add an `axiom`, `opaque`, or `constant` declaration anywhere in the repository." physlib: "Never use the `axiom` declaration." leanerVM bans `axiom`, `sorry`, `admit`, `unsafe` and `native_decide` in first-party code.
- **Global `Classical`.** formal-conjectures: "Do not use a global `open Classical`."

### T2. Reviewing statements separately from proofs
- leanerVM: "Review every public theorem statement independently of whether its proof compiles. Check that assumptions, quantifiers, direction, error terms, and boundary cases match the intended claim."
- evm-asm `check-statement-tamper.sh`: "The kernel happily re-proves a *weakened* statement; only a human notices the spec got weaker." The script flags signature changes and edits to verifier configuration (gate scripts, axiom allowlist, lakefile, toolchain, CI). It is advisory, and blocking under `--strict` unless the commit carries `[allow-verifier-change]`.
- IEANTN: the `Challenge.lean` files are generated and keep a permanent `sorry`. Solutions live in a separate Lake project and must not import the challenge. Comparator checks them. "Never write a receipt … one you can write attests nothing." A `fingerprint` of each conclusion changes when its meaning changes, and "Never edit a conclusion that anything depends on. Make a new version instead."
- formal-conjectures PROOFS.md: "A file that contains `sorry` can still compile. Before you claim that a theorem is formally proved, inspect its axioms." For a linked proof: "Check that the linked statement implies the repository statement … A repository name, a successful build, or a theorem with a similar name is not enough evidence."
- LeanCIL: "End each new theorem with `#print axioms` … Wrap it in `#guard_msgs` where the axiom set is part of the contract." evm-asm: "Keep `#print axioms` in proof files."
- physlib AI-POLICY: "A human must vouch that each definition, theorem statement, and proof step means what it claims. A clean Lean build proves what was written."
- VCVio CI posts the declarations each PR adds and removes (`declarations-diff.py`). This is informational only.
- PNT+ antipattern list: "**Diverged statement.** … usually surfaces as 'weakened hypothesis to make proof compile'. Ask the author to revert."

### T3. Vacuity and hypothesis hygiene
- **Hypothesis satisfiability is a proof obligation.** VCVio gotcha 14: "A conditional theorem whose hypotheses are jointly uninhabitable is vacuously true, and `#print axioms` cannot detect it." The fix is to ship a kernel-checked witness for the whole bundle, not one per hypothesis. A toy witness shows consistency only and must be labelled as such.
- **Vacuous conclusions.** VCVio crypto.md: "Do not quantify over the target adversary". `∃ reduction, bound ≤ adv` holds for every scheme because "Adversary types carry no resource bound" and "Lean is classical". The same applies to simulators, extractors and distinguishers, and to hypotheses of the form `∀ adv, Adv adv ≤ ε`. "No existing check catches it."
- **Inhabitants and negative tests.** leanerVM: "Give load-bearing configuration and certificate types concrete inhabitants. Add a mutation, counterexample, or negative test for the condition doing the real work." formal-papers: "Provide unconditional non-degenerate joint-hypothesis witnesses for headline theorems".
- **Near-vacuity.** evm-asm tiers: an opcode is `conditional` only when the precondition excludes "a real region of inputs". A single degenerate point stays `partly`. It also names a `…_precondition_reachable` lemma, "the anti-near-vacuity check".
- **Static preconditions.** evm-asm: preconditions hold only information "statically known … before the program runs". There must be "no hypothesis that pre-decides which branch is taken". Every outcome is a disjunct in the postcondition.
- **Shapes to ban.** physlib: "Never use structure fields of type `True`" or "`∃ x, ..., True`", and "Never use a scope-level variable hypothesis that assumes the conclusion".
- **`∃ x, P x → Q`.** formal-conjectures: this "can be trivially true". Check boundary cases (empty types, `x / 0`, `sInf ∅`, `ZMod 0`). "For each hypothesis, ask whether any object can satisfy it."
- **Junk values.** IEANTN: "A statement can typecheck and be *vacuous* rather than false." formal-papers: "guard Mathlib totalizations".
- **Spec is meaning, not constraints.** clean: "Do not define specs by copying, restating, or trivially wrapping the circuit constraints." human-eval-lean: the spec "should not make any logical leaps in order to simplify the verification problem".
- **Hidden hypotheses.** CompPoly: "Avoid blanket section-level `variable [...]` declarations unless every declaration in scope needs them." formal-papers: "no smuggled lemmas, invented regularity hypotheses … or narrowed domains."

### T4. Bounding agent process
- lean4: "*Never* report success on a task unless you have verified both a clean build without errors, and that the relevant tests pass." Also: "If a build is broken, ask the user before attempting any manual cleanup."
- evm-asm: "If a gate cannot run in your checkout, **say so plainly** … a gate claimed but not run is worse than one openly skipped." riscv-zkvm: "If it cannot run, report that explicitly."
- leanprover/skills lean-proof: "Never declare a proof complete while `sorry` placeholders or error diagnostics remain." Also "Write one tactic, check diagnostics … Stop writing tactics after any error."
- lean4-skills: "Theorem/lemma statements and type signatures are off-limits unless the user explicitly requests changes … If a proof seems to require changing a statement or adding a custom axiom, stop and discuss first." "Proof engines … never modify declaration headers (header fence)." Deep mode has sorry budgets, rollback on regression, and a strict regression gate.
- LeanCIL: "Never weaken a contract, precondition or soundness check to make a proof go through. Report an unsupported extraction or composition as an issue instead." IEANTN: "Never weaken a statement … If the stated bound is wrong, say so."
- riemann-hypothesis: "Don't drop conclusions or cut an `iff` to one direction just because current callers don't need the rest." "Don't say it builds."
- leanerVM: "Never weaken validation or silence warnings merely to land a change." "Preserve unrelated work in a dirty tree."
- clean: "do not revert the entire (mostly working) proof block to `sorry`". Fix the failing line instead.
- PNT+ §7 and §13: "A PR titled `close sorry in X` should not introduce two new `sorry`s". "Boxes get checked when you run the checks." No more than 3 open AI PRs at once.
- formal-papers: protected paths (lakefile, toolchain, manifest, `scripts/*.py`, `Meta/**`) must not be edited during paper runs. physlib: the agent must not write PR descriptions or talk to reviewers.
- FlashProve: "Never edit a source file to change a result." "If you lack a value or right, stop and ask whoever runs you." Its reporting rules: give the exit code with the whole last line, and "A test pass shows only expected answers on synthetic inputs."
- formal-conjectures and cslib: build the changed scope with `--wfail`, and keep the full CI sequence for before commit.

### T5. Proof engineering for maintenance
- `simp` style (sources disagree; see §4). CompPoly says "Prefer `simp only [...]` to bare `simp`". The other side: ArkLib says "Do not mechanically expand a short, stable terminal `simp` into a brittle `simp only` list", and mathlib-review says "Terminal `simp` calls should NOT be squeezed". human-eval-lean: "Never, ever, use `simp` followed by some other tactic (non-terminal simp)". riemann-hypothesis: end with flexible `simp`, or pin with `simp only`.
- **Defeq abuse.** mathlib-review: "Needing `erw`, or `rfl` after `simp`/`rw` usually means the API is missing lemmas." clean: "Definitional equality is a **dangerous superpower**". clean REVIEWERS: prefer targeted steps over `exact congrArg _ ih`, and "no `try`".
- **`@[irreducible]` with API lemmas.** evm-asm: mark expensive definitions `@[irreducible]` and prove a small set of lemmas about them. On timeouts: "restructure … rather than raising `maxHeartbeats` — a large heartbeat budget almost always masks the real issue (… an accidentally false goal)".
- **Refinement theorems.** CompPoly: state their facts as `@[simp]` or `@[grind =]` lemmas and close over that set, "not with a hand-written `rw` chain", so an implementation change updates lemmas, not proofs.
- **Kernel-efficient checkers.** CompPoly: use structural `Nat` recursion. "Prove equivalence to the mathematically clean definition once." Avoid transports around huge-exponent certificates.
- **Instances.** CompPoly: "**Never** put `@[simp]` on `instance` declarations." VCVio: "No global instance may conclude `C spec.Domain` …"
- **Proof boundaries.** clean: "Bundle it if it is a proof boundary. Inline it if it is not." A plain helper trace lemma is "brittle".

### T6. Executable code against its specification
- leanerVM: "Native code is an implementation boundary, not proof evidence. Rust FFI, CUDA … require a pure Lean specification, ownership/error contract, differential tests, explicit trust boundary, and an isolated CI lane." "Treat differential tests against pinned Rust … as implementation evidence, not a proof." Claims are bound to exact spec and implementation revisions.
- LeanCIL SOUNDNESS.md keeps a trusted-component table (kernel, semantics, extractor, runtime helpers, deployment profile, verifier and artifact binding, specification). "Hash equality establishes identity, not semantic correctness." "A concrete-input theorem is not a universal method contract."
- FlashProve: "Soundness is proved, in Lean, for the verifier written in Lean … the C++ verifier and the CUDA prover are written to follow the same protocol and are tested against it, not themselves proved." Reports must keep the proved part and the tested part apart.
- riscv-zkvm: "Never hand-edit" the generated extraction. Regenerate it, review the diff, and check the pin. "What a pass establishes" lists what emulator tests do *not* prove.
- evm-asm: the verified core "must NEVER import `Codegen`" (the unverified emitted code), enforced by `check-layering.sh`. VCVio enforces TCB import isolation for `Interop/` and `Extern/` in CI.
- VCVio initsweep: top-level constants evaluated at module load can build a `2^128` enumeration that "pass[es] … the axiom sweep". Marking it `noncomputable` is "*not* a fix".
- formal-papers forbids private `megatheoremAx` axioms that are not kernel-matched to the attribute.

## 3. Candidate additions (at most 5, ranked by soundness risk removed)

Each rule below is meant to be new against the ten existing headings.

1. **Kernel trust base:** CI fails any declaration whose kernel axiom closure leaves `{propext, Classical.choice, Quot.sound}` (so `sorryAx`, `Lean.ofReduceBool`, `trustCompiler` and custom axioms all fail), with no baseline, and also rejects `debug.skipKernelTC`, `addDeclWithoutChecking` and `addDeclCore` in source, because the sweep cannot see them. Sources: ArkLib, VCVio, CompPoly, riscv-zkvm, LeanCIL. This prevents a proof that rests on compiler trust, an admitted lemma or an unchecked declaration from passing as kernel-checked. (evm-asm instead keeps an advisory baseline; see §4.)
2. **Statement lock:** main theorem statements live in a challenge module that the proofs do not edit and are checked by `lake comparator` (same statement, permitted axioms, kernel accepted), and any change to a locked statement or to checker configuration (axiom allowlist, gate scripts, lakefile, toolchain) needs explicit human sign-off. Sources: IEANTN, Lake `comparator` help, evm-asm `check-statement-tamper.sh`, leanerVM. This prevents a weakened statement or a loosened verifier from being re-proved quietly; the existing "repair proofs not statements" heading states the intent but has no mechanism behind it.
3. **Name the witness:** never state soundness or security as `∃ adversary/reduction/simulator/extractor/prover, …`, and never assume `∀ adv, bound`; state the theorem for a named definition. Sources: VCVio crypto.md, gotchas.md §14. This prevents conclusions that `Classical.choice` or exhaustive search makes true for every system, which neither `#print axioms` nor a check that the hypotheses are satisfiable can catch.
4. **No unrun claims:** report every gate you did not run as skipped, with the reason, and never say "proved", "builds" or "passes" without the command's output in hand (for "proved", a `#print axioms` showing only the standard three). Sources: evm-asm, lean4, formal-conjectures PROOFS.md, lean-proof skill, riemann-hypothesis, PNT+ §13. This prevents false success reports from agents, which reviewers then trust.
5. **No escape options:** do not add `set_option maxHeartbeats`, `maxRecDepth`, `synthInstance.*`, `linter.*` or `autoImplicit` in source; make the proof cheaper, and record any exception in a reviewed list at its exact value. Sources: ArkLib, clean, VCVio, evm-asm, leanerVM. This prevents budgets that hide an accidentally false goal or a unification mismatch, and silenced linters that hide unused hypotheses. Sources disagree on `maxRecDepth`: evm-asm allows up to 8000 per file, ArkLib bans it.

## 4. Where sources disagree
- **`simp only` versus terminal `simp`.** CompPoly and clean REVIEWERS prefer `simp only`. ArkLib, mathlib-review and riemann-hypothesis say not to squeeze a terminal `simp`. human-eval-lean bans only non-terminal bare `simp`. clean AGENTS.md prefers `simp_all` over `exact h.1.2`, while clean REVIEWERS.md prefers targeted `simp only`/`rw` over defeq terms. A defensible combined rule: a non-terminal `simp` must be `simp only`, and a terminal `simp` may stay bare.
- **`native_decide` in tests.** formal-conjectures allows it case by case in `category test` declarations. human-eval-lean uses it in tests. physlib allows it when tagged `@[pseudo]`. The verified-systems repos (CompPoly, riscv-zkvm, evm-asm, LeanCIL) ban it everywhere, including generated code.
- **Baseline or zero.** VCVio, ArkLib and CompPoly: no baseline. evm-asm: committed `axiom_baseline.json`, advisory until "soak". VCVio's initsweep does use a per-constant baseline.
- **`sorry` while working.** The lean-proof skill encourages `sorry` placeholders while working. VCVio and PolyFun prefer `stop` on branches. ArkLib allows `sorry` in an open PR but not on main. IEANTN's challenge `sorry`s are permanent by design.

## 5. Keeping instruction files short
- **One canonical file, the rest as pointers.** VCVio, CompPoly and PolyFun make CLAUDE.md a symlink to AGENTS.md ("`AGENTS.md` is the canonical guide"). evm-asm CLAUDE.md says "See AGENTS.md". IEANTN does the reverse (AGENTS.md → CLAUDE.md).
- **Short root file with linked deep docs.** ArkLib docs/wiki: "Use `AGENTS.md` for the one-screen overview and this wiki for details". It also says "Promote recurring agent learnings into `docs/wiki/`". leanerVM follows the same pattern.
- **Read on demand.** VCVio: per-area `docs/agents/*.md` ("Before working in a specific area, read the relevant guide"). formal-conjectures: PROOFS.md and STATEMENTS.md "when the task needs them".
- **Skill files.** formal-papers `.agents/skills/formalize/SKILL.md`, physlib `.agents/skills/…`, clean `skills/lean-mcp/SKILL.md`, ArkLib `docs/skills/`, and leanprover/skills.
- **Per-directory AGENTS.md.** leanprover-community/queueboard-core does this; it is not a Lean proof repository.
- **Don't restate, link.** riscv-zkvm: "Read it before proposing a change … do not restate it here, so the two cannot drift apart." evm-asm: "When a prose convention starts to matter, the move is to **promote it to a check** rather than restate it in docs an agent can ignore."
- **Docs are checked.** VCVio's `validate.sh` runs "agent-docs checks". LeanCIL elaborates the Lean blocks in `skills/` and `docs/`. formal-conjectures: "Remove repetition and details that do not help a contributor complete the task."
- **Length.** No project sets a hard length limit on AGENTS.md. Sizes vary widely: lean4 about 8.7 KB, cslib 6 KB, ArkLib 7.8 KB, against VCVio 43 KB and evm-asm 49 KB.

## 6. Tools that mechanise these rules
- **`lake check`** (core Lake, 2026-12): builds, exports and replays the project in a sandbox and errors "on any use of non-standard axioms". `--paranoid` adds `leanchecker-paranoid`, `con-leche` and `con-ron`. `--from-export` checks a third-party export.
- **`lake comparator`** (core; replaces leanprover/comparator): checks that each named solution theorem has "the same statement as in a challenge Lean file, uses no axiom outside the permitted list, and is accepted by the kernel". Its own caveat: it cannot tell whether the statements mean what was intended.
- **`leanchecker` / `leanchecker --fresh`** (core since v4.28; replaces lean4checker): replays oleans in a fresh kernel and catches environment hacking. It skips `unsafe` and `partial` constants.
- **leanprover-community/axiom-audit:** an allowlist audit over the kernel environment that catches `sorryAx`, `ofReduceBool` and custom axioms through imports and private declarations. It has `--json` output and is exposed in lean-action as `axiom-audit: true`.
- **lean-action inputs:** `leanchecker`, `nanoda` (an independent Rust type checker, with `nanoda-allow-sorry: false`), and `axiom-audit`.
- **Repo-local `axiomsweep --check` and `kernelreplay`** (VCVio, CompPoly, PolyFun, ArkLib): zero-debt accounting with a fixture-tested sweeper.
- **VCVio `check-kernel-bypass.py`:** a source scan for `skipKernelTC`, `addDeclWithoutChecking` and `addDeclCore`.
- **VCVio `initsweep`:** flags top-level constants that build enumerations at module load.
- **Forbidden-tactic scans:** evm-asm and riscv-zkvm `check-forbidden-tactics.sh` (`native_decide`, `bv_decide`), covering generated trees too.
- **evm-asm `check-statement-tamper.sh`:** flags theorem-signature changes and verifier-config edits. **evm-asm `check-heartbeats-approved.sh`:** checks heartbeat overrides against an exact-value list.
- **IEANTN fingerprints and receipts:** detect changes of meaning in conclusions; a verification workflow writes Comparator receipts.
- **formal-papers `lake exe axioms`:** an axiom gate with `megatheorem` pairing; status is stamped from the oleans.
- **ArkLib source-policy gate:** rejects budget, linter, pp and trace `set_option`s, with no waiver file.
- **Advisory diff and duplication tools:** VCVio `declarations-diff.py`, evm-asm `jscpd` and churn reports.
