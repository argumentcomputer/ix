# R20: exhaustive accept-path inventory (release accept surface)

Tree: `/home/sam/repos/ix.e2e-soundness` at `29e4825e0`. Read-only review. I built the inventory from
the handlers, not from help text, D4 or R17. "Accept path" means a command plus the flag, env,
config or input branch that gives a positive verdict (exit 0, `ok:`, `VERIFIED`, `ACCEPT`,
`"ok": true`, a receipt, or an output file whose existence implies a check passed) with a distinct
meaning.

## 0. Summary

- **84 paths** (R01–R84), across `ix` (15 top-level groups), `ixck` (2), `ixcc` (3 commands plus a
  refused `thread-exe`), the EP1 ELF and its scripts, and the `verify-multistark` lean_exe.
- **27 paths are in neither D4 nor R17**: R13, R14, R25, R29, R45, R46, R49, R51, R53, R54, R55, R57, R58,
  R59, R60, R63, R67, R70, R71, R75, R76, R77, R78, R81, R82, R83, R84. R03 and R04 refine existing
  rows.
- **One `theorem:` name is printed** (`IxVM.Refinement.Endpoint.circuitComposed`, R07, and the R06
  route once a `binding` pin exists). The CLI's own text concedes that the theorem is about circuit
  runs, and "that this verifier's acceptance implies such circuit runs is not proved"
  (`ClaimPolicy.lean:616-621`). So **no `ix verify` path prints a theorem that covers its verdict.**
- **Exit 0 although a sub-check failed or did not run:** R81 (the raw EP1 ELF exits 0 and prints
  `#0` when it rejects), R64, R57, R48/R49, R52, R71/R74, R23b, R53/R54/R55 (Rust verifier only, the
  Lean verifier never runs), and any path with `IX_KEY_CHECK_CACHE=1`. Details are in section 3.
- **Mode `.internal` = Rust only.** `BatchVerifier.modeRef` starts as `.internal`
  (`BatchVerifier.lean:71`), and only `ix verify` (`select`, `:115`) and `margin verify --proof`
  change it. Every self-check outside `ix verify` (`ix aggregate`, `prove env --aggregate`,
  `--skip-proven`, `aggregate --ixc`) therefore accepts on the Rust verifier alone, with no
  ClaimPolicy and no `checkFixed`, and still prints "verified".
- **Dispositions:** RELEASE 21, DEV 41, RELABEL 16, REMOVE 6 (section 5).

## 1. Command surface (shipped binaries)

The flake ships `packages.ix` (`Main.lean`), `packages.ixck` (`Ix/Cli/IxckMain.lean`) and
`ixcc-cli`/`apps.ixcc` (`IxCC/IxCC/Cli/Main.lean`) (`flake.nix:620-636`). The lakefile also builds
`ix-compile` (the same `compileCmd`), `verify-multistark`, `check-pinned-profile`, `fri-security`
and `b3sum` (`lakefile.lean:513-547`); docs name `verify-multistark` as a standalone verifier
(`docs/stark-parameters.md:771`). The Rust binaries (`ix-prover`, `ixvm`, `ixvm-native`,
`stark-verifier`, `stark-verifier-native`) are not in the flake outputs or the user docs. They are
treated as developer tools and are not listed as release paths.

`ix`: compile, elab, check {kernel, vm}, prove {claim, env, binding, elab}, aggregate, compress,
verify, env {pack, merge, addr, name}, shard {split, refine, graph, claims}, claim {7}, tree {2},
margin {export, prove, verify}, catalog {assemble, verify, info}, dev {bench, codegen,
validate-lean, diff, decompile, compile-export, net}, legacy {setup, aiur-key, aiur-check,
aiur-chain-key, run-stages, compress, verify}.

Non-accept producers (no verdict): env/*, shard split/graph/claims, claim/*, tree/*, prove
claim/binding, margin prove, catalog assemble/info, legacy aiur-key/aiur-chain-key/run-stages/compress.
`ix verify-host` **does not exist**: `deprecatedVerifyHostCmd` is mentioned in a docstring
(`VerifyHostCmd.lean:15`) but is defined and registered nowhere. Only `ixck verify-host` exists.

## 2. Verdict machinery facts the table relies on

- `ClaimPolicy.theoremApplies` (`ClaimPolicy.lean:677-686`) is true only for a check or checkEnv
  claim on route `.direct` (handwritten IxVM-A) with the binding discharged and no axioms,
  assumptions or literal class. Every compiled, aggregate, shrunk, frontend or dynamic route prints
  `theorem: none`. `--require-theorem` (`:851`, `:1270`, `CatalogAggregate.lean:284`) therefore
  refuses every default route.
- `tools/formal-aiur.keys` has **no `binding` or `binding-c` line**, so `pinnedBinding?` and
  `pinnedCompiledBinding?` return none. D4's AP02 mechanism (`verifyPinnedDefaultBinding`,
  `FormalAiur.lean:2642`, `IX_DEFAULT_BINDING_PROOF`) is dormant. If such a line were added,
  IxVM-A default-table proofs would become `bindingDischarged` and would print `circuitComposed`
  without `--binding-proof`.
- Fixed-IxVM-VK aggregation is **the default** whenever `aggregation-c`/`aggregation-a` is pinned,
  and both are (`FormalAiur.lean:1470-1491`). `IX_AGGR_FIXED_IXVM_VK` overrides it when
  `--aggr-mode` is absent. D4's AP17 describes fixed mode as env-var-only, which is wrong.
- Key-check cache: off by default; `IX_KEY_CHECK_CACHE=1` makes a file under `~/.ix/cache` stand in
  for `checkFixed` and `checkOuter`'s key check, and `IX_NO_KEY_CHECK_CACHE` forces it off
  (`BatchVerifier.lean:244-341`). The pinned and full outer checks share one record
  (`outerRecord`, keyed on an empty `fixed`).
- Env vars that only frame bytes (each checked against a pin): `IX_TILING2_OUTER_DIR`
  (digest-checked against compiled-in pins, `FormalAggregate.lean:1332-1345`),
  `IX_IXVM_COMPILED_{ARTIFACT,PIN,PIN_DIGEST,DIGEST,VK_DIGEST}`, `IX_AIUR_ARTIFACT[_DIGEST]`,
  `IX_AGGR_ARTIFACT[_DIGEST]` and `IX_AIUR_CACHE` (when `ixvm-c` is committed, `checkCompiledIxvm`
  always enforces the committed pin without `--dev-keys`, `FormalKeys.lean` `checkCompiledIxvm`),
  `IX_MAX_PROOF_BYTES`, and `IX_STORE_DIR`/`--store`. A proof given as a store address is rehashed
  (`VerifyCmd.lean:25-32`, `FormalAiur.lean:2182`), so the store frames bytes only. Exception: role
  tables read from the store in `resolveRoleTableBytes` (`ClaimPolicy.lean:742-751`) are hash-checked.
- Env vars or caches that change meaning: `IX_KEY_CHECK_CACHE`, `IX_AGGR_FIXED_IXVM_VK`,
  `IX_AIUR_CIRCUIT_VERDICT` (`ix check vm`), `IX_TABLE_ADMISSION_CACHE` (the label only; it no
  longer relaxes policy, `ClaimPolicy.lean:308` discards `tableAdmitted`), the shard-proof index
  (`--record` writes it; `--skip-proven` and resume read it), and `IX_DEFAULT_BINDING_PROOF`
  (dormant).

## 3. Inventory

Columns: **Path** (exact flags) · **Verdict** (`file:line` of the success print or exit) ·
**Checks and trust** · **Theorem** (name; the hypotheses beyond accept; the unverified code between
the theorem's function and the verdict) · **Exit 0 on failed sub-check?** · **D4/R17**. "LRP" =
Lean batch verifier + Rust + pure-Lean production verifier (`BatchVerifier.check:158-192`). Unless
stated otherwise, every `ix verify` path also runs `ClaimPolicy.admit` (`:804`) and the installed
IO.Ref checks (G-1: no proof that the installed function is the named one).

### 3.1 `ix verify`, direct IXAIUR2

| ID | Path | Verdict | Checks and trust | Theorem | Exit 0 on failed sub-check? | D4/R17 |
|---|---|---|---|---|---|---|
| R01 | `ix verify P` (default `ixvm-c`, `.ixa` from cache, `allowAutoBuild := false`) | `FormalAiur.lean:2877` "ok: proof … verifies claim …", exit 0 | `resolveCompiledIxvmArtifact` + `checkLoadedProgramIdentity` + `checkCompiledIxvmIdentity` against the `ixvm-c` and `ixvm-c-pin` lines (embedded keys file) + row cap + LRP + `checkFixed`. Check/checkEnv only by default | none printed. Strongest: cdecc ∘ SDF `…single_run…pinned_of_checkLinked`, hyps Hcli ∪ Hcomp (D4 §1.2) | no; with `IX_KEY_CHECK_CACHE=1`, `checkFixed` can be skipped | AP03 |
| R02 | R01 + `--ixe E --ixes M` | same; plus `shardsCover` (`:2718`) and `prepareShards`. Every requested shard must be covered (`:2880`) | `assumptionsDischarged := !expected.isEmpty && shard.isNone` (`:2857`) | none; coverage glue unproved | no | AP09 |
| R03 | R02 + `--shard K` | same | expected = one shard's claim; assumptions **not** discharged, so they need `--allow-assumptions` | none | no | AP09 (refines it) |
| R04 | R01 + `--binding-proof B` for a non-default table | `:2784` "ok: binding proof …" + `:2877` | binding proof verified with the same system; `checkPinnedLiteralRoles` | none (compiled routes never name one) | no | refines AP01/AP03 |
| R05 | `--ixvm-vk VK` (compiled, pure) | `:2877` + `productionNotice` | `loadCompiledIxvmVkWithPin` (`:2898-3045`): embedded pin, `vk_blake3`, `validateV6`; `checkProduction` (pure + Lean, **no Rust, no `checkFixed`**) | none | no (`checkFixed` never runs; O-4) | AP04 |
| R06 | `--backend ixvm-a P`, no `--binding-proof` | `:2877` | `artifact` + `FormalKeys.checkSystem ixvm-a` (`:3162-3171`) + LRP + `checkFixed` | none printed (no binding pin) | no | AP02 (as it actually runs) |
| R07 | `--backend ixvm-a --binding-proof B P` | `:2784`, `:2877`, prints **`theorem: IxVM.Refinement.Endpoint.circuitComposed`** | as R06 | `circuitComposed` (`IxVM_A_Refinement/Endpoint/ComposedResidual.lean:367`) **exists, but it is about circuit runs**: no theorem joins `ixVerifyOnce` acceptance to those runs (the CLI says so itself, `ClaimPolicy.lean:616-621`); O-1 `CircuitSound` premises | no | AP01 |
| R08 | `--backend ixvm-a --ixvm-vk VK` | `:2877` | `loadPinnedVk` + `checkProduction` | none | no (`checkFixed` skipped) | AP05 |
| R09 | any of these + `--rust-verifier` | `:2877` + `rustOnlyNotice` | Rust only; `checkFixed` and `checkOuter` return early (`BatchVerifier.lean:323`, `:513`) | none | **yes by design**: the Lean checks are skipped | AP06 |
| R10 | `--dev-keys` + explicit IxVM (`--ixvm-compiled`, `--aiur-artifact`, `--ixvm-vk` or a non-pinned `IX_IXVM_COMPILED_ARTIFACT`) | `:2877` + warnings | committed pin not enforced (`devKeysForIxvm`, `:1013`) | none | n/a | AP07 |
| R11 | `--allow-uncertified-ixvm` (`--ixvm-compiled` with an unauthenticated or uncertified pin, or `--ixvm-vk` without a pin) | `:2877` + WARNING | pin metadata not trusted | none | n/a | R17 new |
| R12 | `--qrom64` (with LRP or `--ixvm-vk`) | `:2877` + the QROM line (`BatchVerifier.lean:182-184`, `:221-223`) | adds `verifyBatchBytesPinnedLogDeg23`; refuses recursive proofs | `ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond` (`Ix/Cert/MultiStark/BatchLogDeg23.lean`), printed as prose; fixed-trace and oracle assumptions (P-2) | no | AP08 |
| R13 | `--partition-only --ixe E --ixes M` | `FormalAiur.lean:2734-2736` "Partition coverage checked off circuit. No proof was verified.", exit 0 | `shardsCover`, `prepareShards`, `pruneEmpty` | none | n/a (no proof) | **new** |
| R14 | `--record` (with `--ixe --ixes`) | writes `ShardProofIndex` (`:2876`) | an index entry that `--skip-proven` later trusts after a Rust-only re-verify (R53) | none | n/a | **new** |

### 3.2 `ix verify`, claim-policy relaxations

These apply to every route above and below. Each admits a claim kind or condition that is refused
by default (`ClaimPolicy.refusal:305-338`, `kindRefusal:276-302`). No theorem covers any of them.

| ID | Flag | Meaning admitted | D4/R17 |
|---|---|---|---|
| R15 | `--allow-eval-claim` | eval claims and Mode-2 `EvalDischargedClaim`: "no normal-form guarantee" | R17 |
| R16 | `--allow-reveal-claim` | reveal claims (no typing) | R17 |
| R17 | `--allow-contains-claim` | contains claims (no typing) | R17 |
| R18 | `--allow-binding-claim` | standalone binding claims | R17 |
| R19 | `--allow-axioms` | user axioms (conditional) | R17 |
| R20 | `--allow-assumptions` | undischarged assumption trees | R17 |
| R21 | `--allow-assumed-binding` | assumed binding | R17 |
| R22 | `--allow-custom-binding` | a custom table or literal class without a proof; also **disables** `checkPinnedLiteralRoles` and sets `bindingEffective := false` (`:840-845`) | R17 |
| R23 | `--allow-custom-literal-support` | custom literal-support roles. **R23b:** if the table bytes cannot be found (no `--binding-env`, no `--ixe`, not in the store), even the trust-anchor (`True`/`True.intro`) check is skipped and only a warning is printed (`ClaimPolicy.lean:780-795`) | R17 (R23b new) |
| R24 | `--allow-elab-claim P` (standalone ElabClaim, frontend `.ixa`) | `VerifyCmd.lean:171` "ok: frontend proof …" | AP12 |
| R25 | R24 + `--frontend-vk VK` (pure path; `--frontend-circuit` selects among 4 circuits) | `FormalAiur.lean:3345-3351` | **new** variant |
| R26 | `--elab-proof E P` (paired) | `VerifyCmd.lean:306` | AP11 |

### 3.3 `ix verify`, shrunk IXSTARK6 v3 (with or without `--aggregate`)

| ID | Path | Verdict | Checks and trust | Theorem | Exit 0 on failed sub-check? | D4/R17 |
|---|---|---|---|---|---|---|
| R27 | 1-hop `compiled-trace-v1`, transparent; profile `compact`, `balanced` or `fast` (the profile byte comes from the envelope, and all three are pinned `shrinker` lines) | `FormalAggregate.lean:1413` + `outerLeanNotice` | `verifyAiurInputsRaw` (Rust) against `pinnedVerifierDigest` → `OuterInputs.parse` → `validateOuterInputs` → `checkPayload` → `pinnedWideEntry` → `checkOuter` (claim, `outerAcceptsStrict`, key check) | notice names `OuterCompact.outerVerify_sound` (`Ix/Cert/MultiStark/OuterSound.lean:159`); `theorem: none`. **`fast` (qpow 24) is accepted under the same verdict as `compact`.** | cache, as R01 | AP19 |
| R28 | 4-hop `lean-tiling2-v1`, bundled pins (`*-lb5` profiles) | `:1413` | `bundledTiling2Pin` + `IX_TILING2_OUTER_DIR` files digest-checked + `outerClaimOkTiling2Checked` | SDF tiling2 capstones; P-7 | cache | AP20 |
| R29 | tiling2 chain of 2..8 hops with `--outer-vk V --outer-vk-digest H --outer-meta M --outer-meta-digest H` | `:1413` | outer key and metadata pinned **only by user-supplied digests** (`checkOuterInputPin`, `:1305-1313`), not by `tools/formal-aiur.keys` | none | n/a | **new** (documented at `quickstart.md:144-146`) |
| R30 | zk variants of R27–R29 (`stark-zk`) | `:1413` + `outerZkNotice` | as above | notice names `outerVerify_zk_sound_pinnedVk_bits_123_7` (exists, `OuterZkSound.lean:365`); no zk end-to-end capstone | cache | AP22 |
| R31 | `--dev-keys` outer (1-hop wide re-derived from local packages; 2-hop wide requires it, `:1382-1385`; tiling2 needs explicit `--outer-*`) | `:1413` + `outerDevKeysNotice` | unpinned | none | n/a | AP21 |
| R32 | shrunk + `--rust-verifier` | `:1413` + `rustOnlyNotice` | `checkOuter` returns early | none | **yes** | AP23 |

### 3.4 `ix verify --aggregate`, IXAGGR2

| ID | Path | Verdict | Checks and trust | Theorem | D4/R17 |
|---|---|---|---|---|---|
| R33 | `--aggregate P` (default: compiled, **fixed mode**, fast path through the embedded `ixvm-c` pin, no `--ixe`) | `FormalAggregate.lean:1555` "ok: aggregate …" + note "verified only against the proof itself" (`:1477`) | `verifyContextCore:249-447` → `verifyAggrWrapper` → `verifyAggrRaw` (LRP + `checkFixed`) | none; CIA/SDF fixed capstones with P-3…P-6; **the root names no set** (G-12) | AP13+AP17 |
| R34 | `--aggr-mode dynamic` | same | dynamic `ix_aggr` | none | AP13 |
| R35 | `--aggregate --ixe E` | same + coverage note (`:1453`) | `claimableConsts` canonical tree (G-13) | none | AP14 |
| R36 | `--aggregate --ixe E --ixes M [--structural-above N]` | same | `expectedFromManifest` with `N`; changing `N` changes the expected root | none | AP15 |
| R37 | `--aggr-vk VK [--ixvm-vk VK]` (fixed or dynamic) | same + `productionNotice` | `checkProduction` (no Rust, no `checkFixed`) | none | AP16 |
| R38 | `IX_AGGR_FIXED_IXVM_VK=0/1` without `--aggr-mode` | same | env var selects the key family | none | AP17 |
| R39 | `--backend ixvm-a --aggregate` (fixed via `aggregation-a` or dynamic; ± `--aggr-vk`) | same | `pinnedAllowedForIxvmAAggr` / `…FixedIxvmA…` | none | R17 new |
| R40 | `--dynamic-claim C --dynamic-vk V --allow-dynamic-circuit VK:ENTRY:NIN:NOUT` (shape 17) over IXAGGR2 or IXSTARK6 | `VerifyCmd.lean:147` / `:1413` | external VK validated by `validateExternalVkBytesForMode` (Lean+Rust, or pure under `--aggr-vk`) | none (C1-5) | AP10 + R17 |
| R41 | `--dynamic-claim C --allow-linked-circuit … --linked-entry L` (Mode 3a) | same | `refusalLinkedClaim:971` | none | R17 |
| R42 | `--aggregate --ixc CAT P` (raw or shrunk root) | `CatalogAggregate.lean:390`/`:397` | per-member `admit` + `catalogRoot` recompute + `verifyAggrWrapper` or shrunk | `aggregated_root_catalog_sound` (`Ix/Cert/Aggr/EndToEnd.lean`) is not printed; `--require-theorem` is refused outright | AP18 |

### 3.5 Legacy, other `ix` commands, `ixck`, `ixcc`, EP1, other executables

| ID | Path | Verdict | What a pass means; theorem | Exit 0 on failed sub-check? | D4/R17 |
|---|---|---|---|---|---|
| R43 | `ix legacy verify --l3-verifier B --l3-verifier-digest H [--dev-srs] P` | `VerifyCmd.lean:68-72` | PLONK, 0-bit post-quantum; `--dev-srs` prints "ok: development…" | n/a | AP24 / R17 |
| R44 | `ix legacy verify --aggregate --aiur-gl …\|--aiur-chain … [--dev-srs]` | `AiurCompression.lean:132/134` | Rust KZG; `--dev-srs` prints "development-only: algebraic checks passed", exit 0 | yes, with `--dev-srs` (known trapdoor) | AP24 |
| R45 | `ix legacy aiur-check` | `AiurCompression.lean:170-172` exit 0 | artifact/key/setup consistency | n/a | **new** |
| R46 | `ix legacy setup [--bn254\|--bls12-381\|--dev-srs]` | `CompressionCmd.lean:93-95` | Ignition SHA-256; `IX_KZG_SRS` substitutes the file; `--dev-srs` exits 0 having checked nothing | yes (`--dev-srs`) | **new** |
| R47 | `ix catalog verify CAT [--deep]` | `CatalogCmd.lean:160` "[catalog] OK" | Rust `rsCatalogVerifyFFI`; recomputes roots, and `--deep` rehashes pieces | n/a | AP25 |
| R48 | `ix margin verify --root H [--leaf\|--const] INC` | `MarginCmd.lean:404/425` "ok: verified … inclusion" | Merkle against an unauthenticated root (a note on stderr) | **yes**: the root is not authenticated | AP26 |
| R49 | `ix margin verify --table T INC` (no root, no proof) | same | root taken from an unverified JSON table | **yes** | **new** |
| R50 | `ix margin verify --proof P [--table\|--root]` | same | `verifyCheckEnvBackingProof:111-161` re-parses `verifyCmd` with **only** `[proof]` or `[--aggregate, proof]`: the user's verify flags are dropped (no `--ixe`, so no coverage) and the compiled route is hard-coded; mode is `.lean` | none | AP27 |
| R51 | `ix margin export --proof P -o T` | `MarginCmd.lean:211` "ok: exported margin table" | reads the proof's root with **no verification** (`readCheckEnvRootFromProof`, `:102-107`) and stamps `proof` into the table JSON | n/a | **new** |
| R52 | `ix check vm [--ixe/--ixes/--claim] [names]` | exit 0 from `FormalAiur.run:2569-2636` | executes the circuit only; circuit-only assertions are **skipped unless `IX_AIUR_CIRCUIT_VERDICT=1`** | **yes** (default skips them) | R17 |
| R53 | `--skip-proven` (`check vm`, `prove claim`/`env`) and `shard refine` reuse; `prove` resume | `FormalAiur.lean:2365` "verified proof … in the shard-proof index; reused" | `verifyWrapper` in mode `.internal` = **Rust only**, no policy | **yes**: no Lean verification | **new** |
| R54 | `ix aggregate --ixe --ixes …`; `ix prove env --aggregate` | `FormalAggregate.lean:1087`/`:1022` "[aiur aggregate] verified coverage of N constants, no undischarged assumptions"; `--report` writes `"verified": true` (`:1027`) | `accept` → `verifyWrapper` in mode `.internal`: **Rust only, no ClaimPolicy, no `checkFixed`** | **yes** | **new** |
| R55 | `ix aggregate --ixc CAT …` | `CatalogAggregate.lean:463` "ok: aggregate proof … verifies the catalog's root" | `acceptCatalog`: Rust only | **yes** | **new** |
| R56 | `ix compile F.lean [-o OUT]` (and `ix-compile`) | `CompileCmd.lean:438`; writes `.ixe` | `compileAndFinalize` → `validateFinalized` → strip → **then §7 circuit metadata is appended after validation** (`:317-329`) when `@[circuit…]` attributes exist; `--no-build` compiles against stale oleans; `--equations` (default on) adds realized theorems | `CompileCorrect.checked` (`CompileCorrect.lean:404`), premises not evaluated (G-26) | n/a | AP36 |
| R57 | `ix compile --allow-partial` | `:415` "PARTIAL…" to stdout, exit 0; `--json` gives `"ok": true` | the grounded subset is written; ungrounded constants are dropped | none | **yes** | **new** |
| R58 | `ix compress P [--mode/--profile/--hops/--tiling2-bundle]` (also `prove env --compress`) | `CompressCmd.lean:488-496` (`--json` `"ok": true`) | `admitForCompress` (policy) + shrink; the input root is not verified by `ix verify` logic | n/a (producer) | **new** |
| R59 | `ix elab S.ix --verify-claim C [--lite]` | `ElabCmd.lean:368` "[elab] VERIFIED" | native replay of commitments only: no typing, no circuit (`quickstart.md:28-31`) | none | n/a | **new** |
| R60 | `ix prove elab --exec-only` | `ProveElabCmd.lean:143` "ok: … executed ElabClaim" | execution, no proof | none | n/a | **new** |
| R61 | `ixck check E` / `ix check kernel E` (whole), `--host-out`/`--host-store` (IXHC v1) | `CheckLeanCmd.lean:1660-1662` + `runExit:741-749` exit 0 only when logical and unconditional | `checkWholeWithCoverage` → `HostAdmission.certify` | `HostAdmission.Checked.no_empty_type` (`Ix/HostAdmission/Theorems.lean:93`), `Checked.logicalModel` (`:58`), `Ix.Kernel.model_exists` (`IxCK/Kernel/MainTheorem.lean:69`); Rust BLAKE3 `implemented_by` (M5) | no | AP28 |
| R62 | R61 + `--host-v2` | same + "IXHC v2" | v2 also binds the executable digest, pins, limits and main partition | as R61 | no | AP28 variant |
| R63 | R61 + `--allow-custom-literal-support` | exit 0 | runs under `RolePins.trustAnchors`: literal-support roles are **not pinned** | `checkBytesStrict_no_empty_type {pins}` (`IxCK/Kernel/Admission/Theorems.lean:1192`); the meaning depends on `pins` | no | **new** |
| R64 | `ixck check --consts/--consts-file/--max` (and per-name `--bench-out`) | `runExit` 0 (`:1797`, `:1853`) "(uncertified per-record verdict)" | per-record; no whole-artifact admission | none | **yes** (L2) | AP29 |
| R65 | `ixck verify-host ADDR E [--statement-file F]` (v1 default) | `VerifyHostCmd.lean:66-72` | `HostAdmission.verifyAddressed` returns `Checked`; v1 omits initial limits, executable and pins | `Checked.*` (as R61; the function returns the `Checked` witness) | no | R17 (`ix verify-host` absent) |
| R66 | `ixck verify-host --v2` | same | binds build id, pins, limits | as R61 | no | R17 variant |
| R67 | `ixck verify-host --allow-custom-literal-support` | same | replays under `trustAnchors` | as R63 | no | **new** |
| R68 | `ixcc verify-exe X` (default grounded; plain kind; cert-mode 01/02) | `IxCC/IxCC/Cli.lean:2273-2306` "executable verified", exit 0 | `verifyExeBytesCertified` | `IxCC.Correct.shipped_of_verifyExeBytesCertified` (`IxCCCorrect/CliCompile.lean:137`); hyps `h` and `hkind = .plain`; the role-table conjunct only when `roleTable = some` | no; `--expect-target/--expect-env` are optional (warning only) | AP30 |
| R69 | verify-exe on a `--stdin` (`.bytes`) or `--machine` executable | same, "kind stdin/machine" | same function | **not covered** (`hkind`) | no | AP30 (O-7) |
| R70 | `verify-exe --shape-only` / `--strict-shape` | same + "certification: shaped…" | level `.shaped` | `shipped_of_verifyExeBytesCertified_shaped*` (`IxCCCorrect/ShapedT.lean:177-213`) | no | **new** |
| R71 | `verify-exe --replay-only` / `--uncertified` | same + "replay-only (shape and grounding NOT enforced)" | level `.replayOnly` | **none**: `shipped_of_…` concludes nothing at this level | **yes**: shape and grounding are skipped by request | **new** |
| R72 | `verify-exe --nat-cells X` on Mode 0x03, scalar shape | `Cli.lean:2146-2193` "grounded (counted-cells…)" | `verifyCellsExeBytesGrounded` | `cellsGrounded_shipped_sound` (`IxCCCorrect/CellsGroundedSound.lean:1054`); hyps `hscalar`, `hroleSome` (P-8) | no | AP31 |
| R73 | the same on Mode 0x03 `certOkT` | "grounded, trap-allowing … no trap-freedom proof" | as R72 | `cellsGrounded_shipped_sound_shapeT` (`:1086`); **`hnoTrap` is a hypothesis about prover input** | no | AP32 |
| R74 | `verify-exe --nat-cells --replay-only --closure E [--cert F]` on non-0x03 | `Cli.lean:2238-2245` "certification: replay-only", exit 0 | `verifyCellsExeCore` replay | none | **yes**; it still exits 0 (the `cf8f56bf3` fix only refuses at the implicit grounded level, `:2194`) | AP33 |
| R75 | `ixcc compile … --exe X [--embed-cert]` at a level | `Cli.lean:2533-2672`; writes X **only after** `verifyExeBytesCertified` accepts its bytes (`Embedded.verified`, `:2306`) | same as R68/R70 for X | as R68/R70 | no | **new** |
| R76 | `ixcc compile -o O / --emit-cert / --no-embed-cert / --nat-cells` | status lines `:1734`, `:2574` | grounded scalar objects cite `checkGroundReplay_*_object_sound` (`IxCCCorrect/GroundObject.lean`, which exists); `--no-embed-cert` and `--nat-cells` report "certification: none" | partly | n/a | **new** |
| R77 | `ixcc check-cert E --root R --cert C [--stdin]` | `Cli.lean:2620`, `:2644` "certificate accepted" + `checkCertStatusLine` | replay only | none named | n/a | **new** |
| R78 | `--experimental --check-ct` / `--split-recheck` | advisory lines | outside cert, claim and trailer | none | n/a | **new** |
| R79 | EP1 ELF `compact`/`balanced` via `Scripts/Ep1/MakeEp1Frame.lean` (pinned inner key + `--expected-claim-digest`) then `Scripts/Ep1/Accept.lean` | Accept exit 0 ⇔ ELF stdout `#1\n` | `verifyEp1{Compact,Balanced}Pinned` | `IxCC.Correct.Ep1Bridge.verify_sound` (`IxCCCorrect/Ep1Bridge/Shipped.lean`) ∘ `…_sound_bits_124_ep1`; O-5, G-24, G-25 | no | AP34 |
| R80 | `tiling2-compact`/`tiling2-balanced` ELF | as R79 | `verifyEp1Tiling2*Pinned` | as R79 + P-7 | no | AP35 |
| R81 | running the EP1 ELF directly | exit 0 on **both** accept (`#1`) and reject (`#0`) (`Scripts/Ep1/Accept.lean:5-11`) | — | — | **yes, by construction** | **new** |
| R82 | `MakeEp1Frame` without `--expected-claim-digest`, or with `--allow-unpinned-inner-vk` | warns, writes a frame, exit 0 | the ELF never binds the inner key or the claim | none | n/a | **new** (G-24 sharpened) |
| R83 | `verify-multistark VK CLAIMS PROOF [--allow-below-floor] [--allow-inactive-prep] [--profile-verifier]` | `Scripts/VerifyMultiStark.lean:94` "ACCEPT", exit 0 | **any VK the user supplies** (no pin); the two `--allow-*` flags relax the profile floor and preprocessed activity | none | n/a | **new** |
| R84 | `ix dev validate-lean`, `ix dev codegen --check` | "PASS" / exit 0 | diagnostics | none | n/a | **new** (already DEV) |

## 4. Defaults weaker than an available stricter option

| Operation | Default | Stricter option it does not use |
|---|---|---|
| verify (aggregate) | `ix verify --aggregate P` binds no environment (the root names no set) | `--ixe E --ixes M` (R36). README:266 documents the weak form |
| verify (any) | no `--require-theorem` | `--require-theorem`, which in practice refuses every compiled route |
| verify (aggregation key family) | fixed mode, selectable by `IX_AGGR_FIXED_IXVM_VK` | explicit `--aggr-mode` |
| verify (shrunk) | accepts the `fast` profile (qpow 24) like `compact` | no flag pins the profile |
| verify-exe | no `--expect-target`/`--expect-env` (warning only) | both supplied from an independent pin |
| verify-host / `ixck check --host-out` | IXHC v1 (does not bind executable, pins or limits) | `--v2` / `--host-v2` |
| check vm | circuit-only assertions skipped | `IX_AIUR_CIRCUIT_VERDICT=1` |
| aggregate / prove env --aggregate | self-acceptance by Rust only | `ix verify --aggregate --ixe --ixes` afterwards |
| prove/check `--skip-proven` | cached proof accepted on the Rust verifier | `--fresh` / `--no-index` |
| EP1 frame | `--expected-claim-digest` optional | supplying it |
| compile | `--equations` on; circuit metadata appended after validation | none available |

The defaults of `ixck check` (whole, logical), `ixcc compile`/`verify-exe` (grounded), `ix verify`
(the LRP mode) and `ix compile` (fail-closed) are the strictest available.

## 5. Proposed dispositions (owner's rule)

Counts are by path ID (84 in total). R23b, the dead `--allow-legacy` flag and the dormant
default-binding path are sub-items, not separate IDs.

- **RELEASE (21):** R01 (W1 P2 + W5 step 7; needs W7 for Hcomp), R02 (W5 step 4), R27 (W3),
  R28 (W3 + W4), R33 only with `--ixe` made mandatory
  (W2; otherwise R36 is the release form), R35 (W2), R36 (W2 step 9), R42 (W2, if
  `aggregated_root_catalog_sound` is wired to the CLI path), R56 (W5 step 6), R61, R62 (W6; theorem
  exists), R65, R66 (the `Checked.*` theorems apply to `verifyAddressed`; label the published names as
  outside scope), R68, R69 (W5 step 5: `.bytes` kind), R70 (theorem exists), R72, R73 (W5 step 6
  merge), R75, R79, R80 (W3).
- **DEV (41):** R03, R04, R05, R06, R07 (until P8), R08, R09, R10, R11, R12 (until M7), R14, R15–R22,
  R23, R24, R25, R26, R29, R30, R32, R34 (unless W2 covers dynamic), R37, R39 (until P8), R40,
  R41, R57, R60, R63, R64, R67, R71, R74, R78, R83, R84.
- **RELABEL (16):** R13 (already says "No proof was verified"; keep exit 0 but not "checked"
  language), R47, R48, R49, R50 (it must not drop the user's flags; or make it R36 internally),
  R51 (it must not stamp an unverified `proof`), R52, R53, R54, R55 ("verified" → "accepted by the
  Rust verifier"; or run `ix verify`'s LRP), R58, R59 ("VERIFIED" → "commitments match"), R76, R77,
  R81 (doc-only: the verdict is the Accept wrapper's), R82 (make `--expected-claim-digest`
  mandatory). Sub-item: R23b must fail closed when the table bytes are missing.
- **REMOVE (6):** R31 (the 2-hop wide and `--dev-keys` outer route), R38 (the env var), R43, R44,
  R45, R46 (legacy, per W6, or move under `ix dev`). Sub-items: the dead `--allow-legacy` flag on
  `ix legacy verify`, and the dormant `IX_DEFAULT_BINDING_PROOF` path unless a `binding` pin is
  added.

**Documented workflows that the DEV moves break:**
- R05/R37 `--ixvm-vk`/`--aggr-vk`: `docs/cli.md:81`, `docs/quickstart.md:124`.
- R29 custom tiling2: `docs/quickstart.md:144-146`, `docs/cli.md:82`.
- R59 `--verify-claim`: `docs/quickstart.md:36`, `docs/cli.md:35`.
- R52 `check vm`: `docs/cli.md:37`, `:113`.
- R48/R50/R51 margin: `docs/quickstart.md:165-172`, `docs/cli.md:67-73`.
- R77 check-cert: `README.md:281-283`.
- R33, if `--ixe` becomes mandatory: `README.md:266`, `:270`.
- R19 `--allow-axioms`: `docs/cli.md:97`, `:107`.
- R12 `--qrom64`: `docs/cli.md:89`.
- R24–R26 ElabClaim: `docs/cli.md:35`.

## 6. Reconciliation

| Mine | D4 | R17 "new" |
|---|---|---|
| R01 | AP03 | — |
| R02, R03 | AP09 | — |
| R04 | AP01/03 (partly) | — |
| R05 | AP04 | `--ixvm-vk` (W6) |
| R06 | AP02 | — |
| R07 | AP01 | — |
| R08 | AP05 | — |
| R09, R32 | AP06, AP23 | — |
| R10 | AP07 | — |
| R11 | — | `--allow-uncertified-ixvm` |
| R12 | AP08 | — |
| R15–R23 | — | policy flags |
| R24, R26 | AP12, AP11 | — |
| R27, R28 | AP19, AP20 | — |
| R30, R31 | AP22, AP21 | — |
| R33, R34 | AP13 (+AP17) | — |
| R35, R36, R37, R38 | AP14, AP15, AP16, AP17 | — |
| R39 | — | IxVM-A aggregate |
| R40, R41 | AP10 | `--allow-dynamic/linked-circuit` |
| R42 | AP18 | — |
| R43, R44 | AP24 | `ix legacy verify` |
| R47 | AP25 | — |
| R48, R50 | AP26, AP27 | — |
| R52 | — | `ix check vm` |
| R56 | AP36 | — |
| R61, R62 | AP28 | — |
| R64 | AP29 | — |
| R65, R66 | — | `ixck verify-host` |
| R68, R69 | AP30 | — |
| R72, R73, R74 | AP31, AP32, AP33 | — |
| R79, R80 | AP34, AP35 | — |

**In D4/R17 but not found in the code:**
- `ix verify-host`: not registered.
- AP02 as a live path: no `binding`/`binding-c` pin exists, so it is dormant.
- AP17 as "env-var only": fixed mode is the default.
- `--allow-legacy` as a release flag: it is defined only on `ix legacy verify`, where it is implied.
- R17's "AP33 fails closed": it still accepts with an explicit `--replay-only`.
- "Mixed IxVM-A/IxVM-C aggregate" as a CLI path: the backend is per command, so it exists only as
  claim content.

**Found here and in neither:** the 27 paths listed in section 0.
