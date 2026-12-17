# Ix 0.5 release soundness audit — shared brief (read fully before starting)

You are one of ~17 independent reviewers on a read-only soundness audit of the
Ix 0.5.0 release candidate (GitHub PR 694, branch `jcb/ixcc`) and of the
CertiFRI revision it pins. A lead auditor merges your report with the others
and re-verifies anything rated High or Critical, so precision matters more
than volume.

## Trees (both are detached, read-only audit worktrees)

- Ix: `/home/sam/repos/ix.audit-694` at `3772dda3b` (latest `origin/jcb/ixcc`).
- CertiFRI: `/home/sam/repos/CertiFRI.audit-05` at `784c2b8` — the rev pinned by
  Ix's `lakefile.lean`, `lake-manifest.json` and `Cargo.toml` (`multi-stark`
  crate lives in `multi-stark/` of that repo; Lean in `CertiFri/`,
  `CertiFriP3/`, `Proofs/CertiFriProofs/`).

Orientation docs (skim the parts relevant to your scope first):
`docs/security.md`, `docs/claims.md`, `docs/cli.md`, `docs/stark-parameters.md`,
`docs/claim-binders.md` (huge; grep it), `AGENTS.md`, `IxCC/AGENTS.md`,
`IxCC/docs/release-0.5-claim.md`, and in CertiFRI `README.md`, `TODO.md`,
`docs/`.

## Hard rules

- READ-ONLY. Do not edit, create, move or delete anything inside either
  worktree or any other repo. No `git checkout/reset/stash/commit/worktree`.
- NO builds or heavy runs: no `lake build`, `lake env lean`, `lake exe`,
  `cargo build/check/test/clippy`, `nix ...`, no prover/benchmark runs. Nothing
  is built in these trees; this is a static review. Small standalone scripts
  (e.g. Python arithmetic to re-derive a security bound) are fine, kept in your
  scratch dir.
- No recursive walks (`find`, `du`, `ls -R`, `grep -r`) over `/nix/store` or
  `$HOME`. Stay inside the two worktrees. Use `rg`/`git grep` with path scopes.
- Third-party source at the pinned revision may be read from
  `~/.cargo/git/checkouts/` or `~/.cargo/registry/src/` (find the exact rev in
  `Cargo.lock` first) — read-only, targeted reads only.
- No network access. Do not spawn sub-agents. Do not ask the user questions.
- Scratch dir for your own notes/scripts and your report:
  `/tmp/claude-1000/s/931617689106/scratchpad/audit/`.

## What we are looking for

Anything by which a false statement can be accepted, or by which the release
claims more than code + proofs deliver. In rough priority order:

1. A verifier (Lean, Rust, in-circuit Aiur, x86 ELF) accepts something it
   must reject: missing/incorrect check, unbound value, transcript element
   not absorbed, malleable or non-canonical encoding, integer/field overflow
   or wraparound, truncation, off-by-one in a bound, wrong domain separation.
2. A gap at a LAYER BOUNDARY: layer A assumes X of layer B, but B does not
   enforce or prove X (e.g. a theorem hypothesis no shipped code checks; a
   digest that binds less than its consumer assumes; a Rust component that
   differs from its Lean model; a value recomputed differently on two sides;
   a default CLI path that skips a gate that a non-default path enforces).
   The user reports that most past bugs were of this kind — weight it.
3. Proof-integrity escapes reachable from a claimed theorem or from executed
   verifier code: `sorry`, `axiom`, `native_decide`, `bv_decide`,
   `implemented_by`/`@[extern]`/`@[csimp]` whose runtime body differs from the
   proved definition, `unsafe`, `opaque`, `partial` on a verifier path,
   `Lean.ofReduceBool`/`trustCompiler`, options that weaken checking.
4. Vacuity and misstatement: hypotheses that are unsatisfiable or never
   discharged for the shipped keys/artifacts; conclusions weaker than the docs
   say; a quantifier in the wrong place; a "soundness" theorem about a model
   that is not the thing that runs; pins/digests/manifests that do not cover
   what they are said to cover; CI gates that cannot fail or are not wired.
5. Under-constrained circuits/AIRs: witness values the prover can choose
   freely, missing range checks, lookups with unconstrained multiplicities,
   selector/padding rows that satisfy constraints with garbage, memory or
   permutation arguments missing an endpoint.
6. Fail-open behaviour: errors swallowed into acceptance, env vars / flags /
   caches / files on disk that silently weaken verification, `--dev`-style
   paths reachable without the flag, TOCTOU on artifacts, exit-code 0 on a
   non-accept.

Out of scope: style, performance, refactoring, pure completeness bugs
(honest prover rejected) — mention those in one line only if severe.

## Disclosed limits

The docs already disclose many limits (e.g. `ChildKnowledgeAfter` is assumed
not proved; multi-hop capstones have no instance at pinned keys; Rust prover
has no proved hiding; frontend circuits are not used by a shipped verifier;
`theorem: none` on default routes; CertiFRI `TODO.md`). Do NOT spend your
report restating them. Do report when (a) a doc claim is stronger than what
you can find in code/theorems, (b) a disclosed limit is worse or broader than
stated, or (c) a disclosed mitigation/guard is not actually implemented on the
path the docs say. Label such items `DOC-MISMATCH`.

## Leads from earlier audits (unverified at this commit — check if in scope)

- Plonky3 Merkle caps do not bind matrices whose height is below the cap
  layer; guards (`HeightBelowCap`, min trace height) were added. Check they
  exist at this pin in Rust verifier, Lean verifier and in-circuit verifier,
  for every cap setting actually shipped.
- In-circuit pruned-multiproof "frontier walk": group-consistency of merged
  queries (p3 `InconsistentGroupOpening` / `InconsistentDuplicateOpenings`)
  was once missing; shorter matrices are authenticated only by injection.
- LogUp multiplicity / row-count bounds (sum of rows < characteristic-related
  bound) parsed but not enforced in some verifier.
- Tamper tests that "pass" because the mutated input fails to parse, not
  because a cryptographic check fires. Test runners that stop at the first
  failing suite and mask later ones.
- Unauthenticated metadata (display names, sidecar JSON, pin files, manifests)
  being trusted by a later stage.

## How to work

- Be adversarial: for each component ask "what does the attacker control here,
  and what forces it to be honest?" Trace values across the boundary to the
  place they are bound (hash, transcript, public input, equality check).
- Read the code that actually runs on the default CLI path, not just the
  theorem. When a theorem is cited, read its full statement and every
  hypothesis; find where each hypothesis is discharged for shipped artifacts.
- Before reporting a finding, try to refute it: look for the guard elsewhere
  (caller, decoder, key check, wire limit). State what you checked.
- Do not inflate. "I could not find where X is checked" after a real search is
  a valid finding at `plausible` confidence; say exactly where you searched.

## Report

Write your full report to
`/tmp/claude-1000/s/931617689106/scratchpad/audit/<your-id>.md` with:

1. `## Findings`, most severe first. Each finding:
   - ID (`<your-id>-N`), one-line title
   - Severity: Critical (accepts false statement on a default path) / High
     (soundness break on a supported non-default path, or a default-path gap
     needing a plausible extra condition) / Medium (weakens a claimed bound or
     binding; needs unusual conditions) / Low / Info; add `DOC-MISMATCH` or
     `DISCLOSED` tags where they apply
   - Confidence: confirmed (read both sides, no guard exists) / plausible /
     speculative
   - Location(s): absolute path + line numbers
   - What is wrong, and a concrete scenario: attacker-controlled input → which
     check is missing → what gets accepted
   - What you checked to try to refute it; what evidence would refute it
   - Suggested fix direction (one or two lines)
2. `## Boundary assumptions` — what your layer relies on neighbouring layers
   to enforce (with file refs), so the lead can cross-check other reports.
3. `## Verified sound` — brief list of things you examined closely and found
   correctly enforced (this is as valuable as findings).
4. `## Coverage` — what you read in depth, what you skimmed, what you did not
   reach. Be honest; an unreviewed area must not look reviewed.

Your final message to the lead: ≤ 500 words — the top findings with IDs,
severity, confidence and file:line, then the coverage gaps. Everything else
stays in the report file.
