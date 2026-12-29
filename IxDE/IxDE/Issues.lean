import IxDE.Issues.Core
import IxDE.Issues.Reviews

/-!
# `IxDE.Issues` — Gate G5 Proof-Gated Issues (`E9 19`) & Semantic Reviews (`E9 1A`) Barrel Module

Re-exports:
- `IxDE.Issues.Core`: `IssueOp` (`E9 19`, wire-identical to `crates/ixde-git/src/issues.rs`),
  fail-closed proof-gated `Close` over `VerifyElabV2` / `CheckEnv` / `F8 03` / `CertiWHIR` /
  `CertiFRI` / `Margin513`, and kernel soundness theorems (`closeIssue_sound`,
  `verifyWitness_rejects_sorryAx`, `verifyWitness_rejects_wrong_env_root`,
  `verifyWitness_rejects_wrong_theorem`).
- `IxDE.Issues.Reviews`: `ReviewRecord` (`E9 1A`, wire-identical to `crates/ixde-git/src/reviews.rs`),
  Case A–D 3-way semantic diff over `IxDE.Store` (`WorkspaceRevision` `E9 0A`), PQ signature
  verification (`F9 20..22`), and candidate-only merge invariant (`review_never_grants_authority`).
-/
