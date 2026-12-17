# Design brief: closing the end-to-end soundness holes in Ix 0.5

You are a design-and-scoping agent. A soundness audit of Ix (PR 694) found that no
machine-checked theorem was wrong, but that executed code accepted things no theorem
covered. The owner now wants the holes closed properly: no hypotheses about
prover-controlled input, no trust delegated to unverified scripts, no unchecked
malicious advice. Your job is to produce an implementable design for one workstream.
A separate implementing agent will write the code and proofs from your design, so it
must be exact.

## Trees

- Working tree to read: `/home/sam/repos/ix.e2e-soundness` (branch `sb/e2e-soundness`,
  at `05f10abcd`, which is `origin/jcb/ixcc` 3772dda3b plus 13 commits including the
  first fixes `1f109ec44` (C1) and `05f10abcd` (H1, M1-M9)). Use `git -C` there for
  history and diffs.
- CertiFRI at the pinned rev: `/home/sam/repos/CertiFRI.audit-05` (read-only).
- Audit results: `/home/sam/repos/ix-pr694-audit/REPORT.md` (read it first, in full)
  and the per-reviewer reports in `/home/sam/repos/ix-pr694-audit/reviewers/`.

## Hard rules

- READ-ONLY. Do not edit, create or delete any file in either tree. Do not commit.
- No builds, no `lake`, no `cargo`, no `nix`, no test runs, no network.
- No sub-agents.
- Never run `du`, `find`, `ls -R` or any recursive walk over `/nix/store` or `.lake`.
- Write only your design note, to the path your prompt names, under
  `/tmp/claude-1000/s/931617689106/scratchpad/audit/`.
- Read function and theorem bodies end to end. Do not rely on names or docstrings.

## The target property

For every way a user obtains an "accept", there is one Lean statement of the form
"accept implies the user's claim holds", whose only hypotheses are either
(a) named cryptographic or machine-model assumptions that belong in a reviewed ledger,
or (b) facts that the same shipped binary evaluates on that path.
Nothing prover-supplied may be assumed well-behaved: each prover-chosen input is
either bound by the claim hash, checked by executed code, or quantified over in a
theorem whose conclusion does not depend on it.
No unverified script sits between a proof and a verdict.

## What your design note must contain

1. **Current state**: the exact definitions, theorems and call sites involved, with
   `file:line` at `05f10abcd`, and what each proves or checks today.
2. **Target statements**: the exact Lean statements (full signatures, as you would
   write them) to add or change, and the definitions they need.
3. **Executed-code changes**: each change, where, and whether it alters a compiled
   circuit, a verifying key, or the EP1 ELF bytes (which forces re-pinning).
4. **Proof plan**: for each new theorem, the lemmas needed, which existing lemmas it
   reuses, where it will be hard, and a size estimate in lines of proof.
5. **Order of work** as independent steps an implementer can land one at a time, each
   leaving the tree building.
6. **Adversarial tests**: the negative-control fixtures to add (well-formed but
   malicious inputs), and where.
7. **Open questions and risks**: anything you could not settle by reading.

Be concrete and brief. No preamble. Your final message back must be at most 400 words:
the design in outline, the re-pinning consequences, the effort estimate, and the
biggest risk.
