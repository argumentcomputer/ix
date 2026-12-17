# Handoff: the 0.5 soundness work outside the kernel

2026-12-17. For a colleague taking over everything in `PLAN.md` except the con-leche port.
The port (PLAN.md section W9: the kernel, on branch `kernel-0.5`) is the only part the
current owner keeps. Everything else is yours: sections W1 to W8.

## The goal

**Owner's direction: the whole pipeline is certified end to end.** From Lean source to the
final "accepted", there must be no way to get a proof of `False`, or any claim that does not
hold, accepted by a verifier. At the same time the pipeline should stay as complete as
possible: valid proofs keep being accepted, and features are proved, not switched off.

Concretely:

- Every way any command can say "accepted" has a Lean theorem: accepted implies the claim
  holds. The theorem is about the code that actually runs.
- The only things trusted are named and few: the cryptographic assumptions (hashes, the
  proof system), that Lean's logic is consistent, and Lean's kernel checking our own proofs.
  Nothing is trusted because a script or a CI job checked it.
- A feature is proved, not hidden. A switch that skips a check or trusts the prover cannot
  be part of any verifier that prints "accepted".
- Aggregation is certified for the whole tree, not only the top check.

Today no `ix verify` path has such a theorem. None of this work is started. Everything in
the plan is design and review notes made by reading the code, not by running it. Before
fixing a finding, write a test that shows it.

## Start here

- Branch: `sb/e2e-soundness` (locally `e2e-soundness-upstream`).
- Read `AGENTS.md` (the ten rules), then `plans/e2e-soundness/PLAN.md` sections 1 to 3, then
  the workstream you are starting. Each workstream names the review notes behind it; they
  are in the same directory.

## The work: seven tracks

Tracks A to E and G can start now and run in parallel. Track F waits for the kernel port.

### A. Aggregation, certified end to end (PLAN.md W2, W8). The main track.

**The problem.** When proofs are combined into one, the theorems prove only the top check.
Everything underneath comes from the hypothesis `ChildKnowledgeAfter`. As used it proves
nothing: the capstone proofs would still go through if the in-circuit check of child proofs
accepted everything. 159 of 507 claim theorems carry it.

**What has to be built.**

1. **A real soundness theorem for the whole tree**, replacing the hypothesis. The sketched
   route (`R24-recursion-assumption.md`): model the circuits' hash calls as oracle calls,
   name the extractor, and bound the error across all nodes. Expected result: roughly
   123 − log2(work) − log2(nodes) bits, with one heuristic that must be named (the concrete
   hash stands in for the oracle). The design is a sketch and has not been reviewed: review
   it before building on it.
2. **`AcceptedSound`**, proved for leaf and inner nodes. The leaf half exists at one size
   bound.
3. **Composition by the tree order the circuit enforces**, with acyclicity derived and not
   assumed. Delete the roughly 40 superseded definitions and the ordering hypotheses nothing
   executed establishes.
4. **Every join shape covered.** Shapes 15 and 16 and validators 10 and 11 have no planned
   theorem (W2 step 8a).
5. **The shrink paths.** On one-hop EP1 and four-hop, the outer verifier never accepts inner
   nodes in the model, so even the aggregation root is assumed today. This must be closed
   too for "end to end".
6. **Meaning of a conditional root**, and of an aggregate mixing IxVM-A and IxVM-C leaves:
   define and prove, or refuse them.
7. **The off-circuit route** `ix verify --ixe --ixes`: a theorem, or removal.
8. **One capstone**: accepted aggregated proof implies every leaf claim holds. Its last step
   uses the per-leaf fidelity theorem from track F.
9. Correct `docs/security.md:116` ("123-bit PCD" is the top check only) once the real figure
   is proved.

### B. Every way to get "accepted" has a theorem (PLAN.md W5, W6)

No dependency on the kernel. `R20-accept-surface.md` lists 84 different ways a command can
end in "accepted" (a command plus the flags that change what it checks). Each one gets a
theorem. The few that cannot have one, because they exist to skip a check (development keys,
Rust-only checking, caches that replace a check), stop being verifiers: they move under
`ix dev` and never print "accepted".

- Theorems for every kind of proof the system produces: direct, aggregated, one-hop shrunk,
  four-hop shrunk, every claim kind (check, eval, reveal, contains, binding), proofs with
  axioms or assumptions (with a stated conditional meaning), and prover-chosen circuits.
  Order: direct, aggregated, one-hop shrunk, then the rest.
- **The one exception: zero-knowledge.** The zero-knowledge variants do not have to be
  certified for 0.5. They stay available, clearly marked as in progress: the command says
  on every run that its result is not covered by a theorem yet, the docs say the same, and
  no privacy claim is made. Soundness of the outer zero-knowledge verifier is already proved
  (123.7 bits); what is missing is the standalone verifier for it and any proof that the
  shipped prover hides the witness. A zero-knowledge flag must never change what a certified
  command accepts.
- Commands that exit 0 after a failed or partial check must fail. The standalone EP1
  verifier exits 0 on reject; the others are listed in W6.
- Environment variables that change what is trusted leave the verify paths (list in W5
  step 3).
- Defaults become the strictest setting. Today every command except `ix verify` checks with
  the Rust verifier only and still prints "verified".
- A ledger with one row per way to accept, naming its theorem; report-only first, then
  enforced in CI. CLI strings and docs are generated from it.
- Docs change with the commands (`docs/quickstart.md`, `docs/cli.md`, `README.md`).

### C. Nothing is trusted because a script checked it (PLAN.md W7)

The theorems rest on 21 groups of facts about pinned artifacts that only scripts or CI
check today. Each becomes a theorem or a check the verifier itself runs.

- Wire the existing `hRunTrans` proof into the build so theorems can cite it.
- Run the key checks inside the verifier at verify time.
- Two hypotheses about every run (`hDLTrace`, `hWf`/`hStep`) need proofs.
- Instantiate every capstone's hypotheses together at the shipped artifacts. No capstone has
  this today.
- **Tie every circuit key to its program by a proof.** A theorem about IxVM-C is about a
  Lean program, but what runs is a circuit identified by a key. Today scripts check that the
  key is that program, compiled. For IxVM-C's 2,436 functions and 317 circuits no single
  kernel proof is feasible, so this needs certificates the kernel checks per function and
  per circuit, for IxVM-C, IxVM-A, the aggregation program and the recursion circuits. It is
  the largest item of unknown size in the handoff: scope it first, and report early if it
  cannot be finished, because the only fallback is a named assumption per artifact, which
  the owner would have to accept.

### D. Standalone EP1 verifier and the shrink chain (PLAN.md W3)

- Now, steps 1 to 4 and 6: the verifier takes the claim bytes, computes what it expects
  itself, and pins the inner aggregation key; `ix verify` calls the same function. Close the
  boundary gaps listed in W3.
- Later, steps 5 and 7: the ELF build and its pins. They wait for the unified certificate
  mode on `sb/ixcc-unify` and for the key regeneration at the end of the kernel port.

### E. Circuit hardening (PLAN.md W4)

- Now: the rows marked "no key change" (keygen refusals, differential gates, CI checks, the
  bridge to CertiFRI's schedule).
- Coordinate: the rows that change keys (strict codec, FRI schedule check, the four-hop key
  check). They must land before the single key regeneration.

### F. IxVM-C verifier and the fidelity theorems (PLAN.md W1). After the kernel port.

"Accept means the verifier checked exactly the constants the claim names." The kernel port
deletes most of the code these theorems would be about, so the proofs start when the
inductive route (W9 stage K3) has landed.

- Prepare now: the theorem statements, the decoder that takes no prover input, and tests
  for each finding in W1's tables that the port does not close.
- Then: the single-proof theorem, the aggregate theorem (used by track A step 8), the main
  theorem restated over the decoded input, and the statement lock.
- The small verifier cleanups in W1 (missing data rejects instead of falling back, one
  driver, `CheckEnv` containment always enforced) touch the same files as the port. Agree
  with the kernel owner who does them and when.

### G. Try to break it

The bar is that nobody can think of a way to get a false claim or a malicious input
accepted. Theorems cover what they state; this track looks for what they do not.

- For every theorem, a test on real artifacts that a false claim is rejected through that
  exact command, at the byte level.
- Attack every input the verifier reads from an untrusted party: proofs, claims, `.ixe`
  files, keys, certificates, command-line flags. Malformed, truncated, duplicated,
  re-ordered and oversized inputs must all be rejected, never treated as empty.
- Differential runs: IxVM-A against IxVM-C, and both against the host kernel and Lean
  itself, on every fixture.
- Independent review of each theorem statement before its proof is written: does it say
  what the command prints? Several earlier statements were found false or empty on review.
- Keep a list of every attack tried, with the test that now covers it.

## Rules for working alongside the kernel port

- Do not edit `IxCK/Kernel/`, the IxVM-C verifier's kernel-facing code, or any circuit pin.
- Keys are regenerated once, at the end, for everyone. Never regenerate or hand-edit a pin;
  if a pin gate goes red from your change, say so and stop.
- Announce any change that alters claim digests or circuit keys before it lands, so it is in
  before the regeneration.
- Base your branch on `sb/e2e-soundness`. The kernel work is on `kernel-0.5`; `jcb/ixcc` also
  moves quickly, so agree a merge rhythm early.

## Open questions, yours to work out

The plan does not settle these. Work each one out, write down the answer and why, and bring
it to the owner only where marked: those change what is trusted or what users see.

**Design**

1. **How is recursion soundness actually proved?** The route in
   `R24-recursion-assumption.md` is a sketch nobody has reviewed. Is the oracle model right
   for the deployed circuits? What exactly is the heuristic that remains, and can it be made
   smaller? What bit level comes out for realistic tree sizes?
2. **How are circuit keys tied to programs?** What does a per-function and per-circuit
   certificate look like, how large is it for 2,436 functions and 317 circuits, and how long
   does the kernel take to check them? Can the compiler emit them as it compiles?
3. **Is "Lean to Ixon" proved or assumed?** The claim is about compiled constants; the user
   cares about their Lean source. The default is to prove the correspondence. Find out what
   that takes.
4. **What does an accepted proof with assumptions or axioms mean?** State the conditional
   meaning precisely, for a single proof and for an aggregate whose leaves have different
   assumptions.
5. **Aggregates that mix IxVM-A and IxVM-C leaves:** give them a meaning and a theorem, or
   refuse them.
6. **Four-hop chain:** hash the previous hop's key inside the circuit, or commit the hop
   keys and check them outside? Either changes keys; pick the one with the smaller trusted
   part.
7. **Prover-chosen circuits:** the proof system has no theorem for keys chosen by an
   adversary. What statement is provable there, and is it worth having?
8. **The shrink paths in the recursion model:** today the outer verifier never accepts inner
   nodes in the model. Does the theorem from question 1 extend to them, or do they need
   their own argument?

**For the owner's sign-off once you have an answer**

9. **The exact list of named assumptions.** Every theorem statement depends on it. Keep it
   as short as you can make it and justify each entry (PLAN.md decision 1).
10. **The bit level stated at release**, for single proofs and for aggregated ones, and how
    the quantum-setting figure is stated (PLAN.md decision 6, and the `--qrom64` row in W6).
11. **Old EP1 verifier builds:** withdraw them at 0.5? (PLAN.md decision 7)
12. **Anything you find that cannot be certified in time.** Say so early, with what is
    missing; do not leave it accepted without a theorem.

## Already decided, so you do not reopen it

- The whole pipeline is certified end to end, with every feature proved and nothing trusted
  on a script's word (decisions 2 and 3).
- Zero-knowledge is the exception: not certified in 0.5, clearly marked as in progress.
- Aggregation is fully certified end to end (decision 13).
- IxVM-A stays in release, fully proved. Its move to the new inductive route is part of the
  kernel port.
- The kernel is fixed once for 0.5 by porting from con-leche; prover-supplied inductive
  models are deleted in both verifiers.
- Old `.ixe` files from the retired Rust compiler are not supported.
- Breaking changes to constant IDs are acceptable if the kernel port needs them.
