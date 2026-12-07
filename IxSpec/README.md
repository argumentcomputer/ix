# IxSpec

A smaller, standalone Lean 4.34.1 project for navigating the exact definitions
and main theorem statements of **IxCK** (and next **IxCC**), with all main
theorem proof bodies replaced by `sorry` and the large proof trees excluded.

## Build

```sh
cd IxSpec
lake build
```

(Uses Lean `4.34.1`, zero external Lake dependencies — no Mathlib/Batteries/Blake3
needed for IxCK.)

## Start Navigating

Open [`IxSpec.lean`](IxSpec.lean) or jump directly into:

| Module | What it covers |
| --- | --- |
| [`IxSpec/IxCK/Admission.lean`](IxSpec/IxCK/Admission.lean) | Certified Ixon byte entry (`checkBytes`): model existence (`checkBytes_has_model`), no proof of `False` (`checkBytes_no_proof_of_False`, `checkBytes_no_False_theorem`), authentication (`checkBytes_authentic`), role-table admission (`checkBytes_binding`), resource bounds (`checkBytes_resources`), fidelity (`checkBytes_reading`, `checkBytes_consts`, `checkBytes_refines_ref`), strict admission (`checkBytesStrict_*`), and user-axiom policy (`checkBytesUnder_*`). |
| [`IxSpec/IxCK/Kernel.lean`](IxSpec/IxCK/Kernel.lean) | Core declaration fold (`Ix.Kernel.Cached.checkDecls`): `model_exists`, `checkDecls_consistent`, `no_False_theorem_accepted`, `checkDecls_model_values`, `checkDecls_skels`, `checkDecls_installs`, `checkDecls_consts`, `checkDecls_refines_ref`, `checkDecls_ok_iff_PB`, `checkDecls_iff_userAxioms`. |
| [`IxSpec/IxCK/Tier.lean`](IxSpec/IxCK/Tier.lean) | Typing tier (`partial`/`unsafe`) & logical fence: `checkDecls_closed`, `checkTierC_typed`, `checkDecls_checkTierC`, `checkBytesTiered_has_model`, `checkBytesTiered_typed`. |
| [`IxSpec/IxCK/Resource.lean`](IxSpec/IxCK/Resource.lean) | Resource mode-checker soundness: `defaultOk`, `readsRespectErasure`, `checkSound` (`ModeSafe`, `runR`). |

## Key Definition Files

Every underlying definition is copied verbatim from `IxCK/` (with only the
unused tail of `RoleData.lean` trimmed, and the few specification predicates
that lived inside proof files extracted without their proof imports):

- **Set-theoretic semantics & 14-law model:** `IxCK/Kernel/SetTheory/Core.lean`, `IxCK/Kernel/Denotes.lean`
- **Certified byte entry & byte checks:** `IxCK/Kernel/Admission.lean`, `IxCK/Kernel/Admission/Bytes.lean`, `IxCK/Kernel/Admission/Tier.lean`
- **Ixon wire format & reader:** `IxCK/Ixon/Types.lean`, `IxCK/Ixon/Codec.lean`, `IxCK/Ixon/Canonical.lean`, `IxCK/Kernel/Ixon/Reader.lean`, `IxCK/Kernel/Ixon/RoleTable.lean`
- **Core kernel checker & fold:** `IxCK/Kernel/Core.lean`, `IxCK/Kernel/Checker.lean`, `IxCK/Kernel/Cached/Installed.lean`, `IxCK/Kernel/Rules/Rel.lean`
- **Resource mode model & checker:** `IxCK/Resource/Statement.lean`, `IxCK/Resource/Eval.lean`, `IxCK/Resource/Check.lean`
