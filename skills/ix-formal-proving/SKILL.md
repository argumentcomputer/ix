---
name: ix-formal-proving
description: Write, verify, debug, and decompose formal proofs in Ix (Lean v4.37.1, IxCK certified kernel, IxCC certified compiler, CertiFRI STARK soundness). Use for axiom hygiene, typed Lean/IxON interfaces, Recheck/BinaryCert errors, and large proof RSS/heartbeat triage.
license: Apache-2.0
---

# Formal Proving in Ix (Lean `v4.37.1` · `IxCK` · `IxCC` · `CertiFRI`)

Every trust-bearing claim in Ix compiles to a Lean `v4.37.1` theorem audited to depend ONLY on `[propext, Classical.choice, Quot.sound]`. Keep proofs small, linear, single-source, and free of ad-hoc serialization.

## Mandatory Rule: Typed Lean Data / Canonical `IxON` Over JSON

Do **not** introduce JSON files, `Lean.Json.parse`, or `--json`-first internal schemas for metadata, pins, diagnostics, certificates, manifests, or Lean↔Rust FFI boundaries.

- **In-repo data & pins:** Use typed Lean structures / `def` constants checked at build time (no silent fallback on missing fields; contrast the historical `hop_pins` bug where `Lean.Json.parse` error collapsed multi-hop metadata silently).
- **Wire / cross-binary transport:** Use canonical `IxON` codecs with proved round-trip theorems (template: `IxCC.Exe.Cert.CellsGroundedPayload.decode_encode`, `IxCC.Recheck.BinaryCert.decode_encode_recheckBodyV1`).
- **Human output:** Format directly from the typed Lean struct; never parse formatted text or JSON back into logic.
- **Only exception:** Untrusted external third-party CLI/HTTP APIs that mandate JSON — parse once at the outer edge straight into a typed Lean/Rust struct.

## The Verification Loop

1. **Settle the theorem statement & spec DAG firewall first.** Separate specs (definitions, wire codecs, abstract models) from proofs and concrete certificates. Never weaken a conclusion or add a hidden hypothesis to make a goal close.
2. **State `set_option autoImplicit false`** at the top of every new Lean file so typos never become silently quantified type variables.
3. **Build the smallest affected target** with `lake build <Module>` (for standalone kernel closure: `lake -d IxCK build --wfail <Module>`; for compiler closure: `lake -d IxCC build <Module>`).
4. **Fence every capstone theorem** with `#guard_kernel_axioms` (`IxCK`) or `#guard_msgs in #print axioms` (`IxCC` / `Ix`), expecting exactly `[propext, Classical.choice, Quot.sound]`.
5. **Run the repository gates** before finishing:
   - `IxCK`: `lake -d IxCK build IxCK.Kernel.Binding.Audit` (axioms + strict import allowlist)
   - `IxCC`: `check-build-graph`, `check-trusted-externs --hygiene`, `check-trusted-externs --linked --nm nm`
   - Docs & skills: `lake env lean --run Scripts/CheckDocs.lean --check-claim-policy`
   - Filters & pins: `Scripts/CheckCiFilters.lean`, `Scripts/CheckSharedLakePins.lean`

## Anti-Habit Table (`IxCC.Tools.TrustLedger.auditHygiene` & `IxCK.Kernel.Audit`)

| Forbidden / Risky Habit | Why Blocked | Required Alternative |
|---|---|---|
| Omitting `set_option autoImplicit false` | Silent typo becomes universally quantified variable | Put `set_option autoImplicit false` after imports |
| `sorry`, `admit`, `axiom`, `sorryAx` | Unsound proof hole; fails `auditHygiene` & `#guard_kernel_axioms` | Prove by cases/induction or keep open work off `main` |
| `native_decide`, `decide +native`, `bv_decide` | Pulls `Lean.ofReduceBool` / `Lean.ofReduceNat` / `trustCompiler` | Prove directly, or use `decide +kernel` on tiny bounded terms |
| `Lean.trustCompiler`, `Lean.reduceBool`, `Lean.reduceNat` | Bypasses kernel reduction; banned in `SourceScan.forbiddenNames` | Pure kernel proof; audit via `#guard_module_axioms` |
| `skipKernelTC`, `addDeclWithoutChecking`, `addDeclCore` | Bypasses Lean kernel TC; banned even as dotted suffix | Standard checked elaboration only |
| `@[extern]` in audited `IxCC`/`IxCK` sources | Unverified native escape hatch; `auditHygiene` enforces 0 | Pure Lean; isolate host FFI strictly outside certified closure |
| `unsafe` or `partial` in production/proof libs | Breaks totality / soundness; only `IxCC/Tools/{Check,SourceScan}.lean` allow `partial` | Structural recursion or explicit `fuel : Nat` |
| Unlisted `@[implemented_by]` or `@[csimp]` | Replaces checked code at runtime; `TrustLedger` pins exact 6 proved `@[csimp]`s | Keep exact proved `csimp` equality theorem and register if justified |
| Importing `Blake3`, `Blake3.Rust`, `Blake3.C` in `IxCC` | Pulls native Rust/C backend into pure closure | Import `Blake3.Pure` only (verified by `check-trusted-externs --linked`) |
| `Lean.Json.parse` / ad-hoc JSON schemas | Runtime stringly-typed failures, silent missing-field defaults | Typed Lean struct + canonical `IxON` codec with `decode_encode` |
| Giant monolithic proof file or `simp [*]` | Exponential elaboration RSS / heartbeat blowup | Shard leaf proofs in parallel + `simp only [...]` (see [references/large.md](references/large.md)) |
| Weakening postcondition / accepting vacuous `requires` | Proves `False → P` and passes CI without testing code | Plant manual bugs in the body/codec and verify the proof/test fails |

## Canonical Module Prelude

### `IxCK` Certified Kernel Module
```lean
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports

set_option autoImplicit false

namespace Ix.Kernel.<Area>
-- ... theorems ...
#guard_kernel_axioms Ix.Kernel.<Area>.<theorem> [propext, Classical.choice, Quot.sound]
end Ix.Kernel.<Area>
```
Import allowlist for standalone `IxCK.Kernel`: `Init`, `Std`, `IxCK.Kernel`, `IxCK.Address.Core`, `IxCK.Ixon.Types` (denylist: `IxCK.Kernel.Admission`, `IxCK.Kernel.Audit` inside core kernel proofs; zero `Mathlib`/`Aiur`/`Ix`).

### `IxCC` Certified Compiler / Proof Module
```lean
set_option autoImplicit false

namespace IxCC.Correct
-- ... theorems ...
/-- info: 'IxCC.Correct.<theorem>' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.<theorem>
end IxCC.Correct
```
Note: `IxCC` checks exact module hygiene via `IxCC.Tools.TrustLedger.auditHygiene` and proves `@[csimp]` rewrites only within the 6-entry allowlist in `IxCC/IxCC/Tools/TrustLedger.lean`.

## Where to Read More

| Need | Read |
|---|---|
| Lean `v4.37.1` / `IxCC` `Recheck` / `BinaryCert` error string → 1-line fix | [references/errors.md](references/errors.md) |
| Verified signature-only catalog for `IxCK`, `IxCC`, `CertiFRI` | [references/lemmas.md](references/lemmas.md) |
| 12-step decomposition, validator-over-heuristic, bug-planting & 6-step RSS/heartbeat triage | [references/large.md](references/large.md) |
| Full `IxCC` trust-ledger rules | [IxCC/IxCC/Tools/TrustLedger.lean](../../IxCC/IxCC/Tools/TrustLedger.lean) |
| Full `IxCK` binding non-vacuity witness & shard layout | [IxCK/Kernel/Binding/Witness.lean](../../IxCK/Kernel/Binding/Witness.lean) |
