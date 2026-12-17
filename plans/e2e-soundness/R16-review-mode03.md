# R16: review of `cf8f56bf3` and `05f10abcd` (Mode 0x03 parity, H1, M1-M9, L1/L6/L8/L10)

Tree: `/home/sam/repos/ix.e2e-soundness` (HEAD `29e4825e0`; both commits are ancestors,
`05f10abcd` before `cf8f56bf3`). `eb96327d4` is still **not** an ancestor, so D4 §4.3's merge
hazard about the trap-allowing label is pending, not yet live. This was a read-only review: I ran no
builds, no `lake`, no tests. Every "passes" below means "the code reads so". Line numbers are at
HEAD unless stated.

## Summary table

| Item | Status | One line |
|---|---|---|
| 0x03 `checkSeedClosure` (KF-4, `tableRestrictsDefault`, N5 modes) | MITIGATED | Executed in the verifier through the same function as 0x01/0x02. No theorem consumes it. No fixture. |
| 0x03 `checkCanonicalRelevance` | MITIGATED (canonicity only) | Same function. Not consumed by a theorem. |
| 0x03 `DefAsserts` | MITIGATED | Executed in the verifier through the cells-specific `checkCellsWithReading`/`checkOptCellsWithReading`, not the 0x01 functions. No `WrittenHonoured` conjunct. |
| 0x03 `claim.policy` | MITIGATED | `policy = .plainRc` is checked, but it is a second copy of the builder's constant. Not in any theorem conclusion. |
| M2 trap-allowing label | CLOSED for the label (accurate on both paths) | The `hnoTrap` gap itself is still open. A roleTable=`none` file still gets "grounded" with no theorem. |
| H1 | DOCUMENTED ONLY (script-level mitigation) | The ELF and its theorem are unchanged. |
| M1 | MITIGATED | Rust compact decoder only. Hops 1-3 in-circuit and non-compact Rust paths are still free. No test. The height set is a second, hand-derived copy. |
| M3 | MITIGATED (notes + docs) | stderr notes only. Plain `--aggregate` without `--ixe` still exits 0. |
| M4 | CLOSED (CLI policy) | The route comes from verifier-side flags and pin checks, not from the prover. No test. |
| M5 | DOCUMENTED + tests widened | |
| M6, M7, M8, M9 | DOCUMENTED ONLY | |
| L1 | CLOSED (label/`--require-theorem`) | The checks are skipped rather than run. No test. |
| L6 | DOCUMENTED ONLY | |
| L8 | CLOSED (CLI, fail-closed default) | The asserts check sits in CLI glue, not in the verifier function. |
| L10 | DOCUMENTED ONLY | The notice still cites `outerVerify_sound` under a hypothesis that no run evaluates. |
| trusted-externs pins | OK | All 3,225 `tracked_files` hashes equal `sha256` of the files at both commits. |
| Tests | NEW PROBLEM (rule 8) | Neither commit adds a negative or positive fixture for any new executed check, except the M5 differential. |
| Capstones | NEW PROBLEM (rules 1/9) | The new witness fields are produced by `_parts` and consumed by nothing. |

## Mode 0x03 (`IxCC/IxCC/Exe/Cert/CellsGrounded.lean`)

The new checks are in the executed, verified function `verifyCellsExeBytesGrounded`, after
`replayCellsGrounded` and before `writeChecked`:

- `:415`: `claim.checkWellFormed && decide (claim.policy = .plainRc)`.
- `:435-436`: `CompileClaim.checkSeedClosure lib.input claim.target cert.base.table limits` (code `exe.cert.kf4`).
- `:437-439`: `Recheck.checkCanonicalRelevance cfg lib.input cert.base.table cert.base.relevance`.
- `:440`: `checkCellsGroundedAsserts` (`:388-392`), which dispatches to `Recheck.DefAsserts.checkCellsWithReading` or `checkOptCellsWithReading` (`IxCC/IxCC/Recheck/Rc/CellsAsserts.lean:75,88`).

All four are `Except` failures in the same `do` block. The CLI maps them through `phase .rejected`
(`Cli.lean:2151-2152`), so they fail closed with a non-zero exit. There is no early return before
them, and no `--allow-*`, `--dev-keys` or environment variable reaches this function. Its only
inputs are `exeBytes`, the optional `--closure` env, which is still tied to `claim.env` at `:425`,
and `limits`. The compile-side self-verify (`Cli.lean:2068`) calls the same function. So does every
0x03 accept path: there are only two callers (`Cli.lean:2068, 2152`), and `verify-exe` without
`--nat-cells` never routes a 0x03 file here.

Same function or a copy, check by check:

- **`checkSeedClosure`:** the same function as `replayRouteCert` (`IxCC/IxCC/Exe/Cert.lean:512,527,546,563,582,596`). It checks `tableRestrictsDefault inp.kernel.acc.table defTable` (`CompileClaim/Closure.lean:470`) and `checkClosureModes` (`:499`). One difference from 0x01: it runs on `lib.input`, after `NatLib.prepare`, while 0x01 uses the ingress `inp`. This matters only if `prepare` changes `kernel.acc`. I did not check that.
- **`checkCanonicalRelevance`:** the same function.
- **`DefAsserts`:** a different function. The cells-specific `checkCellsWithReading` is pre-existing (`563b90ffc`) and was already run at compile time (`Cli.lean:2033,2038`). Internally it calls the shared `check` over a cells context. That is reasonable given the different artifact type, but it is not the function `check_writtenHonoured_spec` is stated about at the replay level.
- **`policy`:** checked against a literal `.plainRc`. This is a second copy of the builder's choice at `:232`. Unlike 0x01's zeroRc branch, there is no `selectRcPolicyForSrc` check, but 0x01's `.plainRc` branch has none either, so the two modes are at parity.

**Theorems.** `CellsGroundedWitness` gained the fields `claimPolicy`, `seedClosure`, `seedClosureOk`,
`canonRel` and `defAssertsOk` (`:588, 602-609`), and the `verifyCellsExeBytesGrounded_parts` proof
was repaired to produce them (`:660-666, 722-731`). No `cellsGrounded_*` statement changed:
`cellsGrounded_shipped_sound` and `_shapeT` (`IxCC/IxCCCorrect/CellsGroundedSound.lean:1054,1086`)
destructure `w` and never use the new fields, and their conclusions have no `ClosureAccepted`,
`WrittenHonoured` or policy conjunct. `grep` finds no use of the new fields outside
`CellsGrounded.lean`. D4 §2.6 asked for exactly that conjunct. So the checks are executed code with
no theorem, which is a lemma no capstone consumes (rule 9). `cellsGroundedClaim` still copies
`vg.claim.policy` into the public `Claim` (`CellsGroundedSound.lean:321`). It is now constrained by
execution, but not by any theorem.

**Bypass attempts.**
- No input satisfies the new checks while keeping the original problem. A non-default role table now fails `tableRestrictsDefault`, so the D4 (ii) gap is closed in execution.
- One remaining hole: `claim.roleTable = none` (unbound env) is accepted. The builder writes it (`:230`), `checkWellFormed` checks only arity (`CompileClaim.lean:148`), and the CLI prints "grounded" (`Cli.lean:2183`). Yet every `cellsGrounded_shipped_sound*` needs `hroleSome`. Whether `checkSeedClosure` rejects an unbound table is unverified. This predates both commits, but it means the "grounded" label is unbacked on that path.

**Tests.** `cf8f56bf3` adds no test files. There is no adversarial fixture: no non-default table, no
mode violation, no asserts violation, no non-`plainRc` claim. The only honest-positive signal is
the pre-existing compile self-verify, which I did not run.

## M2 label (`05f10abcd`)

It is printed on two paths:
1. `verify-exe --nat-cells` on a 0x03 file (`Cli.lean:2183-2188`), gated on `vg.isScalarShape`.
2. `compile --grounded --embed-cert --exe` (`Cli.lean:2590-2594`), gated on `isScalarShape? == some true`.

`compilePlan` serves only `compile` and `check-cert` (`:2685`), and `check-cert` is handled first,
so the label condition and the `groundedExe` condition (`:2005`) coincide. `none` therefore cannot
reach the trap-allowing text by accident.

The label is accurate on both paths: `_shapeT` takes `hnoTrap`. The plain "grounded" label is
accurate only when `roleTable = some _` (see above). It becomes false after an `eb96327d4` merge (D4
§4.3), which is not yet the case. Weaknesses that remain: the level is still called "grounded", the
release doc only describes the label, and `hnoTrap` is undischarged. So the label is CLOSED and the
soundness gap is DOCUMENTED.

## H1 (scripts)

`Scripts/Ep1/MakeEp1Frame.lean` (`makeFrame`, new `innerKeySpec?`/`expectedClaimDigest?`) and
`MakeEp1Tiling2Frame.lean` compare header bytes 70..102 with the third field of a
`tools/formal-aiur.keys` line, and optionally compare 102..134 with `--expected-claim-digest`. The
ELF, `OuterCompiledPinned` and `verifyEp1CompactPinned_sound_bits_124_ep1` are untouched.

**What remains open.** The checks are script-level only. A frame is a file, the ELF reads its claim
words directly, and nothing in the ELF or its theorem records that the script ran. The script can
also be told not to check: `--inner-key <any 64-hex>`, `--inner-key aggregation`/`aggregation-a`,
or `--allow-unpinned-inner-vk`, and the claim check is off by default with only a warning.

A relying party handed an ELF and a frame still cannot conclude:
- **Inner key:** that the inner system is `aggregation-c`.
- **Statement:** which Ix claim, if any, the claim digest denotes. No tool computes `BLAKE3(serializeClaims #[buildClaim aggrEntry (pubInput allowed (Ix.Claim.ser c)) #[]])` from a claim. `allowed` depends on pinned digests the relying party must derive, and `pubInput` uses Rust BLAKE3.
- **Policy:** that `ClaimPolicy` admits the claim.

The theorem still names no claim.

**Other problems.**
- Two copies of the key-file parser (`frameInnerVkPin`/`t2InnerVkPin`, `isHex64`/`t2IsHex64`), a third copy of the inner-key decision next to `ix verify`'s `Address.blake3 aggr.key` (rule 5).
- No negative fixture.

Status: DOCUMENTED ONLY. The docs now say so correctly (`ep1-bridge.md`, `claims.md` item 7, `VerifyEp1Elf.lean:49-51, 418`).

## M1 (`crates/stark-shrinker/src/compact_codec.rs`)

**Algorithm.** I compared `canonical_log_arities` (`:251-284`) step by step with
`CertiFri.foldSchedule`/`foldScheduleFrom`/`logArityForRound` (`CertiFRI.audit-05/CertiFri/Schedule.lean:27-63`)
and `scheduleOfShape`/`distinctLogHeights` (`MultiArity.lean:113-127`). Ix's executed Lean copy is
`scheduleOfShape32` (`Ix/Cert/MultiStark/OuterCompiled.lean:2466-2486`, with an equality lemma at `:10868`).

- **Same steps:**
  - Sorting and dedup match `insertDesc`.
  - `max_fold` matches: Rust's guard `next < cur` versus Lean's truncated `cur - next`. The invariant `next < cur` holds while it matters, because `la ≤ cur - next` and pending advances on equality.
  - Pending advances on equality with the head only, in both.
  - The loop ends at `cur ≤ final`.
- **Same output** on: empty heights (`[]`), a single height, `tallest == final` (`[]`), final reached exactly, `max_log_arity` larger than a gap (both cap by `cur - next`), and a pending height below `final` (both use `to_target`).
- **Divergent inputs:**
  - `max_log_arity = 0`: Rust errors, Lean yields zeros.
  - `tallest < final`: Rust errors, Lean yields `[]`.

  Rust fails closed on both, and Lean's value there is unspecified. **No input was found where both accept different schedules.**

**Second copy of the input.** The input height set is a different function. Rust hand-derives it
(`:420-440`): active `log_degrees + zk_shift + log_blowup`, plus opened preprocessed heights
(`trailing_zeros`) with `zk_shift` applied. Lean derives it from the claim shape of every opened
matrix (`claimShape32`). They agree only if the quotient, mask and randomizer matrices never
introduce a new height, and if preprocessed LDE heights really include `zk_shift` in hiding mode. I
did not verify either. A mismatch is a completeness failure, not a soundness one, but there is no
test either way: no Rust unit test, and no tampered-schedule fixture.

**Reach.**
- **Covered:** `decode_v6_from_cursor` (`:1123`) and `decode_v6_zk` (`:1332`), so `decode_v6`, `_pinned`, `_qrom64`, `_zk` and `_zk_qrom64`. That is the Rust verification of compact EP1 terminal proofs, including under `--rust-verifier`.
- **Not covered:** the in-circuit hops 1-3 (`PcsMultiArity.lean`, documented), CertiFRI's bincode `fri_batching.rs` path for non-compact proofs, and anything outside `compact_codec`. The Lean and ELF paths were already canonical.

There is no theorem relating the Rust code to `scheduleOfShape`. Status: MITIGATED.

## M4 (`Ix/Cli/VerifyCmd.lean:205-206`)

`route = compiledFrontend certified program`:
- `program` comes from `selectFrontendKindForElab` (`FormalAiur.lean:3325`), from the claim kind or the relying party's `--frontend-circuit`. Either way it is validated by `expectedBlobAddrFor`.
- `certified` is computed by the verifier (`FormalAiur.lean:3375`, or `3315` for `--frontend-vk`) from `--dev-keys`/`--allow-uncertified-ixvm`, the committed or authenticated pin and the VK digest comparison.

Neither value comes from the prover's bytes. `admit` throws in a `try`, so the verify exits 1
(`VerifyCmd.lean:296-300`), and `--allow-elab-claim` is now required on the paired route
(`ClaimPolicy.lean:290-296`).

Minor problem: the result of `admit` is discarded, and `reportPairedElab` recomputes the statement
through `ClaimPolicy.statement` (`:304`). That is a second decision site. No test. Status: CLOSED.

## L1, L6, L8, L10

- **L1** (`Ix/Cli/ClaimPolicy.lean:836-851`): with `--allow-custom-binding` plus `--binding-proof` on a non-default table, `bindingEffective := false`. The statement and `--require-theorem` now use it, and stderr warns. The label no longer claims discharge. The pins are still skipped rather than checked. CLOSED as a label finding; no test.
- **L6** (`docs/security.md:52`): wording only. DOCUMENTED.
- **L8** (`Cli.lean:2196`):
  - A non-0x03 file now fails by default, because `effectiveCertLevel` defaults to `.grounded` (`:418-419`).
  - `--replay-only`, `--uncertified` or `--shaped` reach the replay path, which prints `certification: replay-only`. That label is accurate.
  - The new `DefAsserts` calls (`:2108-2130`) are in the CLI wrapper `verifyCellsExeCore`, not in `Exe.Cert.verifyCellsExeBytes*`. That places a check in CLI glue (rule 6), although this path claims no theorem.

  CLOSED at CLI level.
- **L10** (`BatchVerifier.lean:451-457`): the notice now names the fixed-root hypothesis but still cites `outerVerify_sound` 124-bit. `VerifyEp1Elf.lean` itself says that hypothesis "is evaluated by no run". DOCUMENTED ONLY.

## trusted-externs.json

`cf8f56bf3` changes `IxCC/Cli.lean` (`d43b…`) and `Exe/Cert/CellsGrounded.lean` (`1248…`).
`05f10abcd` changes `IxCC/Cli.lean` (`978e…`). Each equals the `sha256` of that file at its commit.
I checked all 3,225 `integrity.tracked_files` entries against `git show <c>:IxCC/<path> | sha256sum`
at both commits, and none mismatch. The new import (`IxCC.Recheck.Rc.CellsAsserts`) needed no ledger
change, since the file was already tracked. The values are therefore correct. Whether they were
produced by the regenerator or typed by hand cannot be told from the bytes. Nothing indicates a hand
edit, such as a stale or partial entry.

## New problems
1. **Rule 9:** the 0x03 checks are executed and extracted into the witness, but no capstone consumes them.
2. **Rule 8:** there is no adversarial or honest fixture for any new executed check: 0x03 KF-4, table, modes, asserts and policy; L1; L8; H1 scripts; M1 Rust.
3. **Rule 5:** new second copies:
   - the Rust M1 height set versus `claimShape32`;
   - the `.plainRc` literal at the builder and the verifier;
   - two copies of the keys-file parser in the H1 scripts;
   - the M4 statement recomputed.
4. **Rule 6:** the L8 `DefAsserts` check lives in `verifyCellsExeCore` (CLI), not in the verifier function.
5. **Label:** "grounded" is printed for 0x03 with `roleTable = none`, where no theorem applies. This predates the commits, but the new label logic did not cover it.
