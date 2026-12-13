import IxCK.Address.Core
import IxCK.Kernel.Ref
import IxCK.Kernel.Search
import IxCK.Kernel.Ingress.Records
import IxCK.Kernel.Egress.Projection
import IxCK.Kernel.Ixon.Prelude
import IxCK.Kernel.Ixon.ReaderSpec
import IxCK.Kernel.Ixon.Installed
import IxCK.Kernel.Ixon.Values

/-! # Ix.Kernel

The kernel-side boundary of the certified Ixon checker. The checker
(`Ix.Kernel.Cached.checkDecls` at `.verified`, with `Ix.Kernel.model_exists`)
was originally derived from con-leche and has diverged substantially in this
repository (43 of 445 inherited modules unchanged, 402 modified, and over 220
Ix-only modules, including moded keys, role specifications, a 14-law `Model`,
the typing tier, and rules-tier extensions for IxVM; see `IxCK/Kernel/NOTICE`).
Alongside the checker, this umbrella re-exports Ix's boundary:

* `Ix.Kernel.Reader` (`IxCK/Kernel/Ixon/Reader.lean`, with
  `ReaderSpec`): the Ixon reader from decoded records to
  `Array Ix.Kernel.Declaration`, keyed by the addresses the records'
  references use, and its record-by-record specification;
* `IxCK/Kernel/Ixon/RoleTable.lean`: the role table, its binding-section
  format and canonical decoder (`RoleTable.ofBytes_eq_some_iff`) and its
  well-formedness (`RoleTable.check`); the specification set it binds is
  `IxCK/Kernel/Roles.lean`;
* `IxCK/Kernel/Ixon/{RoleData,Prelude}.lean`: the default role table, its
  evidence records and the Ixon prelude, generated from the compiled Init's
  records (`kernel-pin-gen`);
* `IxCK/Kernel/Ixon/{Installed,Values}.lean`: installation and definition
  values of the fold (`Ix.Kernel.Cached.checkDecls_installs`,
  `Ix.Kernel.Cached.checkDecls_model_defn_values`, beside the fold they
  are about), used by the public theorems;
* `Ix.Kernel.ConstRef` (`Ref`), the decoded-record store
  (`Ix.Kernel.Ingress`, `Ingress/Records.lean`), bounded search outcomes
  (`Search`), and the projection-record writer (`Ix.Kernel.Egress`,
  `Egress/Projection.lean`) that projection reconstruction runs;
* `Ix.Kernel.Audit`: the certified gate's manifest and audits.

### Certified Entry, Boundary Rule & Trust Surface

* **Certified entry:** `Ix.Kernel.Admission.checkBytes`
  (`IxCK/Kernel/Admission.lean`) runs `preflight → uniqueKeys → authenticate →
  admitBinding → decodeRecords → Reader → evidenceOf → preparePrelude →
  checkDecls .verified`. Public theorems (`checkBytes_has_model`,
  `checkBytes_no_proof_of_False`, fidelity, tiered typing, resource limits) live
  in `Ix.Kernel.Admission.Theorems`.
* **Identity boundary rule:** Anything crossing the kernel boundary (claims,
  public values, proof-store entries, assumption sets) is identified strictly by
  cryptographic Ixon `Address`. Internal ephemeral node hashes (`@[computed_field]`
  in `IxCK/Kernel/Cached/ExprNodes.lean`) never escape into serialized artifacts.
* **Typing tier & limits:** Logical declarations carry a set-theoretic model in
  any `Ix.Kernel.SetTheory` (instantiated on Mathlib `ZFSet` in `Models/SetTheory`);
  unsafe/opaque tier declarations carry typing without a logical model. Resource
  caps (`--max-depth`, `--level-budget`, record/blob/byte limits) fail closed
  with exit 6 (`Ix/Cli/KernelLimits.lean`).
* **Axioms & trust census:** Standard Lean axioms `[propext, Classical.choice,
  Quot.sound]` only; `@[computed_field]` in `IxCK/Kernel/Cached/ExprNodes.lean`
  and `Address.admissionHash` (`Ix/Address/Admission.lean`) are the explicitly
  audited runtime substitutions (`Ix.Kernel.Audit.Roots`). -/
